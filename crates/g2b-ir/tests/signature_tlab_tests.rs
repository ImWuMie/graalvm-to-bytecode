use g2b_arch::{DecodedInstruction, MemOperand, OpKind, Operand, RegId, SvmWin64Abi, TargetAbi};
use g2b_ir::{JavaType, MachineBlock, MachineCfg, SignatureResolver, TlabAllocInfo};

#[test]
fn self_zeroing_and_tlab_clobbers_do_not_create_phantom_factory_params() {
    let abi = SvmWin64Abi;
    let param_regs = abi.get_java_int_param_registers();
    let fp_regs = abi.get_java_float_param_registers();

    let vpxor_xmm0 = DecodedInstruction::new(
        0x1010,
        4,
        OpKind::XorFp,
        vec![
            Operand::Reg {
                reg: RegId::Xmm0,
                width_bits: 128,
            },
            Operand::Reg {
                reg: RegId::Xmm0,
                width_bits: 128,
            },
            Operand::Reg {
                reg: RegId::Xmm0,
                width_bits: 128,
            },
        ],
        "vpxor xmm0, xmm0, xmm0".to_string(),
        false,
    );
    let xor_rcx = DecodedInstruction::new(
        0x1020,
        2,
        OpKind::Xor,
        vec![
            Operand::Reg {
                reg: RegId::Rcx,
                width_bits: 32,
            },
            Operand::Reg {
                reg: RegId::Rcx,
                width_bits: 32,
            },
        ],
        "xor ecx, ecx".to_string(),
        false,
    );
    let store_flag = DecodedInstruction::new(
        0x1022,
        3,
        OpKind::Mov,
        vec![
            Operand::Mem(MemOperand::new(Some(RegId::Rax), None, 1, 0x10, 4)),
            Operand::Reg {
                reg: RegId::Rdx,
                width_bits: 32,
            },
        ],
        "mov [rax+10h], edx".to_string(),
        false,
    );
    let store_zero_vec = DecodedInstruction::new(
        0x1025,
        5,
        OpKind::VecMov,
        vec![
            Operand::Mem(MemOperand::new(Some(RegId::Rax), None, 1, 0x20, 16)),
            Operand::Reg {
                reg: RegId::Xmm0,
                width_bits: 128,
            },
        ],
        "vmovdqu [rax+20h], xmm0".to_string(),
        false,
    );
    let store_zero_rcx = DecodedInstruction::new(
        0x102a,
        3,
        OpKind::Mov,
        vec![
            Operand::Mem(MemOperand::new(Some(RegId::Rax), None, 1, 0x30, 4)),
            Operand::Reg {
                reg: RegId::Rcx,
                width_bits: 32,
            },
        ],
        "mov [rax+30h], ecx".to_string(),
        false,
    );
    let ret_ins = DecodedInstruction::new(0x102d, 1, OpKind::Ret, Vec::new(), "ret".into(), false);

    let tlab_blk = MachineBlock {
        id: 0,
        start_va: 0x1000,
        instructions: Vec::new(),
        successors: vec![1],
        exception_targets: Vec::new(),
        tlab_alloc: Some(TlabAllocInfo {
            entry_va: 0x1000,
            continue_va: 0x1020,
            dst_reg: RegId::Rax,
            // A store to the first field was seen before the object's hub
            // was identified. Only an array consumes this register as length.
            length_reg: Some(RegId::Rcx),
            length_imm: None,
            hub_name: "demo.Panel".to_string(),
            java_type: JavaType::Object("demo/Panel".to_string()),
            is_array: false,
            extra_allocs: Vec::new(),
            extra_spills: Vec::new(),
            pre_instrs: Vec::new(),
            post_instrs: vec![vpxor_xmm0],
            clobbered_regs: vec![RegId::Rcx, RegId::Xmm0],
        }),
        jump_table: None,
        write_barrier_cut: None,
    };
    let cont_blk = MachineBlock {
        id: 1,
        start_va: 0x1020,
        instructions: vec![xor_rcx, store_flag, store_zero_vec, store_zero_rcx, ret_ins],
        successors: Vec::new(),
        exception_targets: Vec::new(),
        tlab_alloc: None,
        jump_table: None,
        write_barrier_cut: None,
    };

    let mut array_blk = tlab_blk.clone();
    let array = array_blk.tlab_alloc.as_mut().unwrap();
    array.is_array = true;
    array.java_type = JavaType::Array(Box::new(JavaType::Byte));
    array.hub_name = "[B".into();
    let array_cfg = MachineCfg::from_blocks(vec![array_blk, cont_blk.clone()], 0);
    assert_eq!(
        array_cfg.get_blocks()[0]
            .tlab_alloc
            .as_ref()
            .unwrap()
            .length_reg,
        Some(RegId::Rcx)
    );
    let cfg = MachineCfg::from_blocks(vec![tlab_blk, cont_blk], 0);
    assert_eq!(
        cfg.get_blocks()[0].tlab_alloc.as_ref().unwrap().length_reg,
        None
    );
    let (params, ret) =
        SignatureResolver::infer_from_callee(&cfg, param_regs, fp_regs, &abi, true, false);
    assert_eq!(params, vec![JavaType::Int]);
    assert_eq!(ret, JavaType::Object("demo/Panel".to_string()));
}
