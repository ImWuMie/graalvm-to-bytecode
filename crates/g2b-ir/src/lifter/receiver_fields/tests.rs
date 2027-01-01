use super::*;
use g2b_arch::{SvmWin64Abi, X86_64Decoder};

fn block(id: usize, bytes: &[u8], successors: Vec<usize>) -> MachineBlock {
    let start_va = 0x1000 + id as u64 * 0x100;
    MachineBlock {
        id,
        start_va,
        successors,
        instructions: X86_64Decoder::new()
            .decode_block_fast(bytes, start_va)
            .unwrap(),
        exception_targets: vec![],
        jump_table: None,
        tlab_alloc: None,
        write_barrier_cut: None,
    }
}

fn setup() -> (Trace, Vec<MachineBlock>) {
    let head = block(
        0,
        &[
            0x41, 0x8b, 0x40, 0x0c, // mov eax,[r8+12]
            0x89, 0x44, 0x24, 0x24, // mov [rsp+36],eax
            0x49, 0x8d, 0x0c, 0xc6, // lea rcx,[r14+rax*8]
            0x48, 0x89, 0x4c, 0x24, 0x30, // mov [rsp+48],rcx
            0xe8, 0, 0, 0, 0, // call
            0x8b, 0x44, 0x24, 0x24, // mov eax,[rsp+36]
            0x85, 0xc0, // test eax,eax
            0x74, 0x01, // je
        ],
        vec![1, 2],
    );
    let body = block(
        1,
        &[
            0x48, 0x8b, 0x54, 0x24, 0x30, // mov rdx,[rsp+48]
            0xe8, 0, 0, 0, 0, // call
        ],
        vec![],
    );
    let mut state = AbstractState::new();
    state.insert(
        MachineLoc::Reg(RegId::R8),
        AbstractVal::Ref(JavaType::Object("java/lang/Object".into())),
    );
    let Operand::Mem(mem) = head.instructions[0].get_operands()[1] else {
        panic!()
    };
    let load = FieldLoad::from_object(head.start_va, &mem, &state).unwrap();
    let mut trace = Trace::default();
    trace.loads.insert(head.start_va, load);
    trace.calls.insert(
        body.instructions[1].get_address(),
        "java/io/PrintWriter".into(),
    );
    (trace, vec![head, body, block(2, &[0xc3], vec![])])
}

fn collect(trace: Trace, blocks: Vec<MachineBlock>) -> Vec<ReceiverUse> {
    let mut uses = Vec::new();
    trace.collect(
        &MachineCfg::from_blocks(blocks, 64),
        &SvmWin64Abi,
        7,
        &mut uses,
    );
    uses
}

#[test]
fn spilled_reference_and_guard_must_share_one_unambiguous_source() {
    let (trace, blocks) = setup();
    let uses = collect(trace, blocks);
    assert_eq!(uses.len(), 1);
    assert!(matches!(
        uses[0].origin,
        Origin::Field(FieldLoad { offset: 12, .. })
    ));

    let (trace, mut blocks) = setup();
    blocks[0].instructions.remove(2); // missing decompression
    assert!(collect(trace, blocks).is_empty());
    let (trace, mut blocks) = setup();
    blocks[0].instructions.remove(6); // missing null test
    assert!(collect(trace, blocks).is_empty());
    let (trace, mut blocks) = setup();
    blocks[0].exception_targets.push(1);
    assert!(collect(trace, blocks).is_empty());
}

#[test]
fn a_join_keeps_matching_spills_and_rejects_a_partial_overwrite_on_either_path() {
    let (trace, mut blocks) = setup();
    blocks[2] = block(2, &[0x90], vec![1]);
    assert_eq!(collect(trace, blocks).len(), 1);
    // The call may be visited before this predecessor overwrites the top
    // half of the spill. Its intermediate observation must be retracted.
    let (trace, mut blocks) = setup();
    blocks[2] = block(2, &[0x89, 0x44, 0x24, 0x34], vec![1]);
    assert!(collect(trace, blocks).is_empty());
}

#[test]
fn monitor_compare_exchange_preserves_unrelated_receiver_spills() {
    for (code, expected) in [
        (&[0xf0, 0x49, 0x0f, 0xb1, 0x5a, 0x10][..], 1), // lock cmpxchg [r10+16],rbx
        (&[0xf0, 0x0f, 0xb1, 0x5c, 0x24, 0x34][..], 0), // overlaps [rsp+48]
    ] {
        let (trace, mut blocks) = setup();
        let atomic = block(3, code, vec![]);
        assert_eq!(atomic.instructions[0].get_op(), OpKind::CmpXchg);
        blocks[1].instructions.splice(..0, atomic.instructions);
        assert_eq!(collect(trace, blocks).len(), expected);
    }
}

#[test]
fn stream_field_requires_a_unique_compatible_owner_and_gc_map() {
    let (trace, blocks) = setup();
    let mut uses = collect(trace, blocks);
    let mut skeleton = FieldSkeleton::default();
    for name in ["Sink", "Other"] {
        skeleton.register_jdk_super_size(name, None, 24);
    }
    let field = (
        "writer".to_string(),
        JavaType::Object("java/io/PrintWriter".into()),
    );
    let mut fields = HashMap::from([(("Sink".into(), 12), field.clone())]);
    let mut out = HashMap::new();
    assert!(resolve(&uses, &fields, &skeleton, &mut out).is_empty());
    skeleton.register_synthetic_ref_map("Sink", &[12]);
    assert_eq!(
        resolve(&uses, &fields, &skeleton, &mut out),
        HashSet::from([7])
    );
    let Origin::Field(load) = uses[0].origin else {
        panic!()
    };
    assert_eq!(out[&load].owner, "Sink");
    out.clear();
    skeleton.register_synthetic_ref_map("Other", &[12]);
    fields.insert(("Other".into(), 12), field);
    assert!(resolve(&uses, &fields, &skeleton, &mut out).is_empty());
    fields.remove(&("Other".into(), 12));
    uses.push(ReceiverUse {
        method: 7,
        origin: uses[0].origin,
        receiver: "java/io/PrintStream".into(),
    });
    assert!(resolve(&uses, &fields, &skeleton, &mut out).is_empty());
}

#[test]
fn a_stack_argument_requires_the_same_outgoing_slot_at_every_caller() {
    let mut trace = Trace::default();
    let body = block(
        0,
        &[
            0x48, 0x8b, 0x44, 0x24, 0x60, // mov rax,[rsp+96] (64 frame + 8 return + 24)
            0x48, 0x89, 0x44, 0x24, 0x20, // mov [rsp+32],rax
            0xe8, 0, 0, 0, 0, // call
            0x48, 0x8b, 0x54, 0x24, 0x20, // mov rdx,[rsp+32]
            0xe8, 0, 0, 0, 0, // call
        ],
        vec![],
    );
    trace.calls.insert(
        body.instructions[4].get_address(),
        "java/io/PrintStream".into(),
    );
    let uses = collect(trace, vec![body]);
    assert_eq!(uses.len(), 1);
    assert_eq!(uses[0].origin, Origin::Argument(24));
    let caller = |id, bytes: &[u8]| {
        let mut b = block(id, bytes, vec![]);
        b.id = 0;
        b.instructions.push(DecodedInstruction::new(
            b.start_va + 32,
            5,
            OpKind::Call,
            vec![Operand::BranchTarget(7)],
            "call".into(),
            false,
        ));
        MachineCfg::from_blocks(vec![b], 64)
    };
    let mut cfgs = HashMap::from([
        (1, caller(1, &[0x48, 0x89, 0x44, 0x24, 0x18])), // mov [rsp+24],rax
        (2, caller(2, &[0x4c, 0x89, 0x74, 0x24, 0x18])), // mov [rsp+24],r14 (null)
    ]);
    let try_resolve = |cfgs: &HashMap<u64, MachineCfg>| {
        let mut args = StackArguments::default();
        args.observe(&uses);
        args.output_stores
            .insert(0x1100, "java/io/PrintStream".into());
        let mut params = vec![JavaType::Int; 6];
        let ok = args.extend(7, &HashSet::from([1, 2]), cfgs, &SvmWin64Abi, &mut params);
        if ok {
            assert_eq!(params[6], SystemStream::Out.java_type());
        }
        (args, ok)
    };
    let (args, ok) = try_resolve(&cfgs);
    assert!(ok);
    assert_eq!(args.incoming(7, 64, 6), Some(MachineLoc::Stack(96)));
    assert_eq!(
        args.outgoing(7, 0x1120, 6),
        Some(Some(MachineLoc::Stack(24)))
    );
    assert_eq!(args.outgoing(7, 0x1220, 6), Some(None));
    assert_eq!(args.outgoing(7, 0x1120, 5), None);
    for conflicting in [
        &[0x48, 0x89, 0x44, 0x24, 0x18][..], // no evidence for the stored type
        &[0x48, 0x89, 0x44, 0x24, 0x10][..], // different slot
        &[0x48, 0x89, 0x44, 0x24, 0x18, 0x89, 0x44, 0x24, 0x1c], // partial overwrite
        &[0x48, 0x89, 0x44, 0x24, 0x18, 0xe8, 0, 0, 0, 0], // intervening call
    ] {
        cfgs.insert(2, caller(2, conflicting));
        assert!(!try_resolve(&cfgs).1);
    }

    // An erased reference can share a slot with a known stream. Retain
    // the candidate until a later field pass supplies that exact type.
    cfgs.insert(2, caller(2, &[0x48, 0x89, 0x44, 0x24, 0x18]));
    let mut args = StackArguments::default();
    args.observe(&uses);
    let mut params = Vec::new();
    let callers = HashSet::from([1, 2]);
    args.output_stores.insert(0x1100, "java/lang/Object".into());
    args.output_stores.insert(0x1200, "java/lang/Object".into());
    assert!(!args.extend(7, &callers, &cfgs, &SvmWin64Abi, &mut params));
    args.output_stores
        .insert(0x1100, "java/io/PrintStream".into());
    args.output_stores
        .insert(0x1200, "java/io/PrintWriter".into());
    assert!(!args.extend(7, &callers, &cfgs, &SvmWin64Abi, &mut params));
    args.output_stores.insert(0x1200, "java/lang/Object".into());
    assert!(args.extend(7, &callers, &cfgs, &SvmWin64Abi, &mut params));
    assert_eq!(params, [SystemStream::Out.java_type()]);
    assert_eq!(
        args.outgoing(7, 0x1220, 0),
        Some(Some(MachineLoc::Stack(24)))
    );
    assert!(!args.extend(7, &callers, &cfgs, &SvmWin64Abi, &mut params));
}

#[test]
fn a_forwarded_context_needs_a_proven_field_at_both_ends() {
    let caller = |id: usize, bytes: &[u8]| {
        let mut b = block(id, bytes, vec![]);
        b.id = 0;
        b.instructions.push(DecodedInstruction::new(
            b.start_va + 32,
            5,
            OpKind::Call,
            vec![Operand::BranchTarget(id as u64 + 1)],
            "call".into(),
            false,
        ));
        MachineCfg::from_blocks(vec![b], 64)
    };
    let cfgs = HashMap::from([
        (
            1,
            caller(
                1,
                &[
                    0x8b, 0x42, 0x0c, // mov eax,[rdx+12] (this.context)
                    0x49, 0x8d, 0x04, 0xc6, // lea rax,[r14+rax*8]
                    0x48, 0x89, 0x44, 0x24, 0x18, // mov [rsp+24],rax
                ],
            ),
        ),
        (
            2,
            caller(
                2,
                &[
                    0x48, 0x8b, 0x44, 0x24, 0x60, // mov rax,[rsp+96]
                    0x48, 0x89, 0x44, 0x24, 0x10, // mov [rsp+16],rax
                ],
            ),
        ),
        (
            3,
            caller(
                3,
                &[
                    0x48, 0x8b, 0x44, 0x24, 0x58, // mov rax,[rsp+88]
                    0x8b, 0x40, 0x08, // mov eax,[rax+8] (context.writer)
                    0x49, 0x8d, 0x04, 0xc6, // lea rax,[r14+rax*8]
                    0x48, 0x89, 0x44, 0x24, 0x08, // mov [rsp+8],rax
                ],
            ),
        ),
        (
            4,
            MachineCfg::from_blocks(vec![block(0, &[0xc3], vec![])], 64),
        ),
    ]);
    let compiled = (1..=4)
        .map(|id| {
            CompiledMethod::new(
                id,
                id + 1,
                "Origin".into(),
                format!("method{id}"),
                64,
                false,
                vec![],
            )
        })
        .collect::<Vec<_>>();
    let methods = compiled
        .iter()
        .map(|cm| {
            (
                cm.get_start_va(),
                (cm, cm.get_class_name().into(), cm.get_method_name().into()),
            )
        })
        .collect();
    let callers = (2..=4).map(|id| (id, HashSet::from([id - 1]))).collect();
    let mut skeleton = FieldSkeleton::default();
    for (name, off) in [("Origin", 12), ("Context", 8)] {
        skeleton.register_jdk_super_size(name, None, 24);
        skeleton.register_synthetic_ref_map(name, &[off]);
    }
    let mut args = StackArguments::default();
    args.observe(&[ReceiverUse {
        method: 4,
        origin: Origin::Argument(8),
        receiver: "java/io/PrintWriter".into(),
    }]);
    let mut sigs = (1..=4)
        .map(|id| (id, MethodSignature::new(vec![], JavaType::Void, id != 1)))
        .collect();
    let resolve = |args: &mut StackArguments,
                   sigs: &mut HashMap<_, _>,
                   skeleton: &FieldSkeleton,
                   vtable: &HashSet<u64>| {
        let mut changed = HashSet::new();
        args.resolve_forwarded(
            &DirectCalls {
                cfgs: &cfgs,
                abi: &SvmWin64Abi,
                callers: &callers,
                methods: &methods,
                vtable,
                unmodifiable: &HashSet::new(),
                skeleton,
            },
            sigs,
            &mut changed,
        );
        changed
    };
    let empty = HashSet::new();
    assert!(resolve(&mut args, &mut sigs, &skeleton, &empty).is_empty());
    assert!(args.pending_fields.contains(&("Origin".to_owned(), 12)));
    skeleton.set_seeded_ref_field("Origin".into(), 12, JavaType::Object("Context".into()));
    skeleton.set_seeded_ref_field(
        "Context".into(),
        8,
        JavaType::Object("java/io/PrintStream".into()),
    );
    assert!(resolve(&mut args, &mut sigs, &skeleton, &empty).is_empty());
    skeleton.set_seeded_ref_field(
        "Context".into(),
        8,
        JavaType::Object("java/io/PrintWriter".into()),
    );
    assert!(resolve(&mut args, &mut sigs, &skeleton, &HashSet::from([2])).is_empty());
    assert!(sigs.values().all(|s| s.get_params().is_empty()));
    assert_eq!(
        resolve(&mut args, &mut sigs, &skeleton, &empty),
        HashSet::from([1, 2, 3, 4])
    );
    for (method, off, name) in [
        (2, 96, "Context"),
        (3, 88, "Context"),
        (4, 80, "java/io/PrintWriter"),
    ] {
        assert_eq!(sigs[&method].get_params(), &[JavaType::Object(name.into())]);
        assert_eq!(args.incoming(method, 64, 0), Some(MachineLoc::Stack(off)));
    }
    assert!(resolve(&mut args, &mut sigs, &skeleton, &empty).is_empty());
}
