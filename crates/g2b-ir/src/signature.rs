use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use g2b_arch::{OpKind, Operand, RegId, TargetAbi};
use g2b_svm::{CompiledMethod, SvmMetadata};

use crate::field_resolve::FieldSkeleton;
use crate::jdk_catalog::{JdkApiCatalog, JdkSymbols};
use crate::parallel::ParallelRunner;
use crate::types::sanitize_internal_name;
use crate::{JavaType, MachineCfg, MethodSignature};

#[derive(Debug, Clone, PartialEq, Eq)]
struct RegTypeMap {
    slots: [Option<Rc<JavaType>>; RegId::COUNT],
}

impl Default for RegTypeMap {
    fn default() -> Self {
        Self {
            slots: std::array::from_fn(|_| None),
        }
    }
}

impl RegTypeMap {
    fn get(&self, reg: &RegId) -> Option<&JavaType> {
        self.slots[reg.index()].as_deref()
    }

    fn get_rc(&self, reg: &RegId) -> Option<Rc<JavaType>> {
        self.slots[reg.index()].as_ref().map(Rc::clone)
    }

    fn insert(&mut self, reg: RegId, ty: JavaType) {
        self.slots[reg.index()] = Some(Rc::new(ty));
    }

    fn insert_rc(&mut self, reg: RegId, ty: Rc<JavaType>) {
        self.slots[reg.index()] = Some(ty);
    }

    fn remove(&mut self, reg: &RegId) {
        self.slots[reg.index()] = None;
    }

    fn intersect_with(&mut self, other: &RegTypeMap, skeleton: Option<&FieldSkeleton>) -> bool {
        let mut changed = false;
        for i in 0..RegId::COUNT {
            match (&mut self.slots[i], &other.slots[i]) {
                (Some(v), Some(pv)) => {
                    if !Rc::ptr_eq(v, pv) && **v != **pv {
                        match SignatureResolver::join_flow_type(v, pv, skeleton) {
                            Some(j) => {
                                if j != **v {
                                    *v = Rc::new(j);
                                    changed = true;
                                }
                            }
                            None => {
                                self.slots[i] = None;
                                changed = true;
                            }
                        }
                    }
                }
                (Some(_), None) => {
                    self.slots[i] = None;
                    changed = true;
                }
                _ => {}
            }
        }
        changed
    }
}

struct CallerCfg {
    preds: Vec<Vec<usize>>,
    rpo: Vec<usize>,
    direct_targets: Vec<u64>,
}

#[derive(Default)]
struct CallerAnalysisDelta {
    call_arg_types: HashMap<(u64, usize), Vec<JavaType>>,
    devirt_arg0_types: HashMap<u64, Vec<JavaType>>,
    callee_has_direct_caller: HashSet<u64>,
    call_ret_used: HashSet<u64>,
    call_ret_use_width: HashMap<u64, u16>,
    call_ret_expected_types: HashMap<u64, Vec<JavaType>>,
    forward_ret_types: HashMap<u64, Vec<JavaType>>,
    indirect_slot_called: HashSet<(String, usize)>,
    indirect_slot_ret_used: HashSet<(String, usize)>,
    indirect_slot_ret_width: HashMap<(String, usize), u16>,
    unknown_slot_ret_used: HashSet<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ThisLoc {
    Reg(RegId),
    Stack(i64),
}

#[derive(Clone, Copy)]
struct SignatureContext<'a> {
    meta: &'a SvmMetadata,
    jdk: &'a JdkSymbols,
}

pub struct SignatureResolver;

impl SignatureResolver {
    pub fn resolve_all(
        methods: &[&CompiledMethod],
        cfgs: &HashMap<u64, MachineCfg>,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
    ) -> HashMap<u64, MethodSignature> {
        Self::resolve_all_with_context(methods, cfgs, meta, abi, None, &HashMap::new())
    }

    pub fn resolve_all_with_context(
        methods: &[&CompiledMethod],
        cfgs: &HashMap<u64, MachineCfg>,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        skeleton: Option<&FieldSkeleton>,
        app_factories: &HashMap<u64, (String, String)>,
    ) -> HashMap<u64, MethodSignature> {
        Self::resolve_with_jdk(
            methods,
            cfgs,
            meta,
            abi,
            skeleton,
            app_factories,
            JdkApiCatalog::system(),
        )
    }

    pub fn resolve_with_jdk(
        methods: &[&CompiledMethod],
        cfgs: &HashMap<u64, MachineCfg>,
        meta: &SvmMetadata,
        abi: &dyn TargetAbi,
        skeleton: Option<&FieldSkeleton>,
        app_factories: &HashMap<u64, (String, String)>,
        jdk: &JdkSymbols,
    ) -> HashMap<u64, MethodSignature> {
        let ctx = SignatureContext { meta, jdk };
        let mut vtable_targets: HashMap<u64, String> = HashMap::new();
        let mut method_name_by_va: HashMap<u64, &str> = HashMap::with_capacity(methods.len());
        for &m in methods {
            method_name_by_va.insert(m.get_start_va(), m.get_method_name());
        }
        for hub in meta.get_hubs() {
            for &va in hub.get_vtable() {
                vtable_targets
                    .entry(va)
                    .or_insert_with(|| sanitize_internal_name(hub.get_name()));
            }
        }

        let (vtable_slot_groups, va_to_vtable_group, owner_slot_to_groups, _slot_to_groups) =
            Self::build_vtable_slot_groups(meta, skeleton, &method_name_by_va, app_factories);

        let mut sigs: HashMap<u64, MethodSignature> = HashMap::new();
        let mut pinned_sigs: HashSet<u64> = HashSet::new();
        let mut devirt_candidates: HashSet<u64> = HashSet::new();
        let mut owner_by_va: HashMap<u64, String> = HashMap::with_capacity(methods.len());
        let mut non_static_owner_by_va: HashMap<u64, String> = HashMap::new();
        let param_regs = abi.get_java_int_param_registers();
        let fp_regs = abi.get_java_float_param_registers();

        let init_results = ParallelRunner::par_map_lpt(
            methods,
            |m| {
                cfgs.get(&m.get_start_va())
                    .map_or(0, |c| c.get_blocks().len())
            },
            |_, &m| {
                let va = m.get_start_va();
                let owner_internal = if let Some((app_owner, _)) = app_factories.get(&va) {
                    app_owner.clone()
                } else {
                    sanitize_internal_name(m.get_class_name())
                };

                let is_main = m.get_method_name() == "main"
                    && meta.get_main_class() == Some(m.get_class_name());
                if is_main {
                    return (
                        va,
                        owner_internal,
                        MethodSignature::new(
                            vec![JavaType::Array(Box::new(JavaType::Object(
                                "java/lang/String".to_string(),
                            )))],
                            JavaType::Void,
                            true,
                        ),
                        true,
                        false,
                    );
                }

                let is_clinit = m.get_method_name() == "<clinit>";
                if is_clinit {
                    return (
                        va,
                        owner_internal,
                        MethodSignature::new(Vec::new(), JavaType::Void, true),
                        true,
                        false,
                    );
                }

                let is_app_factory = app_factories.contains_key(&va);
                let is_init = m.get_method_name() == "<init>";
                let is_virtual = !is_app_factory
                    && (vtable_targets.contains_key(&va)
                        || m.get_class_name().contains("$$Lambda"));
                let is_static = !is_init && !is_virtual;

                let Some(cfg) = cfgs.get(&va) else {
                    let ret = if let Some((app_owner, _)) = app_factories.get(&va) {
                        JavaType::Object(app_owner.clone())
                    } else {
                        JavaType::Void
                    };
                    return (
                        va,
                        owner_internal,
                        MethodSignature::new(Vec::new(), ret, is_static),
                        false,
                        false,
                    );
                };

                if !is_init
                    && !is_app_factory
                    && let Some(skel) = skeleton
                {
                    let jdk_ancs = skel.get_jdk_ancestors_with(&owner_internal, jdk);
                    if !jdk_ancs.is_empty() {
                        let (inst_params, _) =
                            Self::infer_from_callee(cfg, param_regs, fp_regs, abi, false, false);
                        if let Some((jdk_params, jdk_ret)) = jdk.resolve_override_signature(
                            &jdk_ancs,
                            m.get_method_name(),
                            inst_params.len(),
                            is_virtual,
                        ) && (is_virtual || !skel.is_interface_class(&owner_internal))
                        {
                            return (
                                va,
                                owner_internal,
                                MethodSignature::new(jdk_params, jdk_ret, false),
                                true,
                                false,
                            );
                        }
                    }
                }

                let (params, mut ret) =
                    Self::infer_from_callee(cfg, param_regs, fp_regs, abi, is_static, is_init);
                let mut needs_ret_refine = false;
                if is_init {
                    ret = JavaType::Void;
                } else if let Some((app_owner, _)) = app_factories.get(&va) {
                    ret = JavaType::Object(app_owner.clone());
                } else if ret == JavaType::Void {
                    needs_ret_refine = true;
                }
                (
                    va,
                    owner_internal,
                    MethodSignature::new(params, ret, is_static),
                    false,
                    needs_ret_refine,
                )
            },
        );

        let mut void_refine_vas: Vec<u64> = Vec::new();
        for (va, owner_internal, sig, is_pinned, needs_ret_refine) in init_results {
            owner_by_va.insert(va, owner_internal.clone());
            if !sig.is_static() {
                non_static_owner_by_va.insert(va, owner_internal);
            }
            if is_pinned {
                pinned_sigs.insert(va);
            }
            if needs_ret_refine {
                void_refine_vas.push(va);
            }
            sigs.insert(va, sig);
        }
        if !void_refine_vas.is_empty() {
            let init_snap = sigs.clone();
            let refined_rets = ParallelRunner::par_map_lpt(
                &void_refine_vas,
                |va| cfgs.get(va).map_or(0, |c| c.get_blocks().len()),
                |_, &va| {
                    cfgs.get(&va).and_then(|cfg| {
                        Self::infer_return_type_with_sigs(cfg, abi, ctx, &init_snap)
                    })
                },
            );
            for (va, ret_opt) in void_refine_vas.into_iter().zip(refined_rets) {
                if let Some(call_ret) = ret_opt
                    && let Some(cur) = sigs.get(&va).cloned()
                {
                    sigs.insert(
                        va,
                        MethodSignature::new(cur.get_params().to_vec(), call_ret, cur.is_static()),
                    );
                }
            }
        }

        if let Some(skel) = skeleton {
            for _ in 0..2 {
                let candidates: Vec<&CompiledMethod> = methods
                    .iter()
                    .copied()
                    .filter(|&m| {
                        let va = m.get_start_va();
                        !pinned_sigs.contains(&va)
                            && !app_factories.contains_key(&va)
                            && m.get_method_name() != "<init>"
                            && m.get_class_name() != "com.oracle.svm.core.code.FactoryMethodHolder"
                            && sigs.get(&va).is_some_and(|s| s.is_static())
                            && cfgs.contains_key(&va)
                            && !skel.is_interface_class(&owner_by_va[&va])
                    })
                    .collect();
                let promoted = ParallelRunner::par_map_lpt(
                    &candidates,
                    |m| {
                        cfgs.get(&m.get_start_va())
                            .map_or(0, |c| c.get_blocks().len())
                    },
                    |_, &m| {
                        let va = m.get_start_va();
                        let cfg = &cfgs[&va];
                        let owner_internal = &owner_by_va[&va];
                        if Self::callee_uses_rdx_as_owner_this(
                            cfg,
                            owner_internal,
                            param_regs,
                            abi,
                            skel,
                            &non_static_owner_by_va,
                        ) {
                            let (inst_params, mut inst_ret) = Self::infer_from_callee(
                                cfg, param_regs, fp_regs, abi, false, false,
                            );
                            if inst_ret == JavaType::Void
                                && let Some(call_ret) =
                                    Self::infer_return_type_with_sigs(cfg, abi, ctx, &sigs)
                            {
                                inst_ret = call_ret;
                            }
                            Some((
                                va,
                                owner_internal.clone(),
                                MethodSignature::new(inst_params, inst_ret, false),
                            ))
                        } else {
                            None
                        }
                    },
                );
                let mut promoted_any = false;
                for item in promoted.into_iter().flatten() {
                    let (va, owner_internal, sig) = item;
                    sigs.insert(va, sig);
                    non_static_owner_by_va.insert(va, owner_internal);
                    devirt_candidates.insert(va);
                    promoted_any = true;
                }
                if !promoted_any {
                    break;
                }
            }
        }

        let cfg_entries: Vec<(u64, &MachineCfg)> = cfgs.iter().map(|(&va, c)| (va, c)).collect();
        let cfg_info_list = ParallelRunner::par_map_lpt(
            &cfg_entries,
            |(_, c)| c.get_blocks().len(),
            |_, &(va, cfg)| {
                let blocks = cfg.get_blocks();
                let n = blocks.len();
                let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
                let mut direct_targets: Vec<u64> = Vec::new();
                for blk in blocks {
                    for &s in &blk.successors {
                        if !preds[s].contains(&blk.id) {
                            preds[s].push(blk.id);
                        }
                    }
                    let scan_ins = |ins: &g2b_arch::DecodedInstruction, out: &mut Vec<u64>| {
                        if ins.get_op() == OpKind::Call
                            && let Some(Operand::BranchTarget(t)) = ins.get_operands().first()
                        {
                            out.push(*t);
                        }
                    };
                    if let Some(ref alloc) = blk.tlab_alloc {
                        for ins in &alloc.pre_instrs {
                            scan_ins(ins, &mut direct_targets);
                        }
                        for ins in &alloc.post_instrs {
                            scan_ins(ins, &mut direct_targets);
                        }
                    } else {
                        for ins in &blk.instructions {
                            scan_ins(ins, &mut direct_targets);
                        }
                    }
                }
                direct_targets.sort_unstable();
                direct_targets.dedup();

                let mut visited = vec![false; n];
                let mut rpo = Vec::with_capacity(n);
                if n > 0 {
                    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
                    visited[0] = true;
                    while let Some((u, ci)) = stack.pop() {
                        let s_len = blocks[u].successors.len();
                        let ex_len = blocks[u].exception_targets.len();
                        if ci < s_len + ex_len {
                            stack.push((u, ci + 1));
                            let v = if ci < s_len {
                                blocks[u].successors[ci]
                            } else {
                                blocks[u].exception_targets[ci - s_len]
                            };
                            if !visited[v] {
                                visited[v] = true;
                                stack.push((v, 0));
                            }
                        } else {
                            rpo.push(u);
                        }
                    }
                    rpo.reverse();
                }
                (
                    va,
                    CallerCfg {
                        preds,
                        rpo,
                        direct_targets,
                    },
                )
            },
        );
        let cfg_info_by_va: HashMap<_, _> = cfg_info_list.into_iter().collect();

        let mut cached_deltas: Vec<Option<CallerAnalysisDelta>> =
            (0..methods.len()).map(|_| None).collect();
        let mut changed_vas: HashSet<u64> = HashSet::new();

        for round in 0..6 {
            let snapshot = sigs.clone();
            let mut changed = false;

            let active_indices: Vec<usize> = if round == 0 {
                (0..methods.len()).collect()
            } else {
                (0..methods.len())
                    .filter(|&idx| {
                        if cached_deltas[idx].is_none() {
                            return true;
                        }
                        let va = methods[idx].get_start_va();
                        if changed_vas.contains(&va) {
                            return true;
                        }
                        if let Some(info) = cfg_info_by_va.get(&va)
                            && info.direct_targets.iter().any(|t| changed_vas.contains(t))
                        {
                            return true;
                        }
                        false
                    })
                    .collect()
            };

            let updated_deltas = ParallelRunner::par_map_lpt(
                &active_indices,
                |&idx| {
                    cfgs.get(&methods[idx].get_start_va())
                        .map_or(0, |c| c.get_blocks().len())
                },
                |_, &idx| {
                    let mut delta = CallerAnalysisDelta::default();
                    let caller_va = methods[idx].get_start_va();
                    let Some(cfg) = cfgs.get(&caller_va) else {
                        return (idx, delta);
                    };
                    let Some(caller_sig) = snapshot.get(&caller_va) else {
                        return (idx, delta);
                    };
                    let Some(CallerCfg { preds, rpo, .. }) = cfg_info_by_va.get(&caller_va) else {
                        return (idx, delta);
                    };
                    let caller_owner = &owner_by_va[&caller_va];

                    Self::analyze_caller_cfg(
                        caller_va,
                        caller_owner,
                        cfg,
                        preds,
                        rpo,
                        caller_sig,
                        param_regs,
                        fp_regs,
                        abi,
                        ctx,
                        skeleton,
                        &snapshot,
                        &devirt_candidates,
                        &mut delta.call_arg_types,
                        &mut delta.devirt_arg0_types,
                        &mut delta.callee_has_direct_caller,
                        &mut delta.call_ret_used,
                        &mut delta.call_ret_use_width,
                        &mut delta.call_ret_expected_types,
                        &mut delta.forward_ret_types,
                        &mut delta.indirect_slot_called,
                        &mut delta.indirect_slot_ret_used,
                        &mut delta.indirect_slot_ret_width,
                        &mut delta.unknown_slot_ret_used,
                    );
                    (idx, delta)
                },
            );
            for (idx, delta) in updated_deltas {
                cached_deltas[idx] = Some(delta);
            }

            let mut call_arg_types: HashMap<(u64, usize), Vec<JavaType>> = HashMap::new();
            let mut devirt_arg0_types: HashMap<u64, Vec<JavaType>> = HashMap::new();
            let mut callee_has_direct_caller: HashSet<u64> = HashSet::new();
            let mut call_ret_used: HashSet<u64> = HashSet::new();
            let mut call_ret_use_width: HashMap<u64, u16> = HashMap::new();
            let mut call_ret_expected_types: HashMap<u64, Vec<JavaType>> = HashMap::new();
            let mut forward_ret_types: HashMap<u64, Vec<JavaType>> = HashMap::new();
            let mut indirect_slot_called: HashSet<(String, usize)> = HashSet::new();
            let mut indirect_slot_ret_used: HashSet<(String, usize)> = HashSet::new();
            let mut indirect_slot_ret_width: HashMap<(String, usize), u16> = HashMap::new();
            let mut unknown_slot_ret_used: HashSet<usize> = HashSet::new();

            for d_opt in &cached_deltas {
                let Some(d) = d_opt else {
                    continue;
                };
                for (k, v) in &d.call_arg_types {
                    call_arg_types
                        .entry(*k)
                        .or_default()
                        .extend(v.iter().cloned());
                }
                for (k, v) in &d.devirt_arg0_types {
                    devirt_arg0_types
                        .entry(*k)
                        .or_default()
                        .extend(v.iter().cloned());
                }
                callee_has_direct_caller.extend(d.callee_has_direct_caller.iter().copied());
                call_ret_used.extend(d.call_ret_used.iter().copied());
                for (&k, &w) in &d.call_ret_use_width {
                    call_ret_use_width
                        .entry(k)
                        .and_modify(|cur| *cur = (*cur).max(w))
                        .or_insert(w);
                }
                for (k, v) in &d.call_ret_expected_types {
                    call_ret_expected_types
                        .entry(*k)
                        .or_default()
                        .extend(v.iter().cloned());
                }
                for (k, v) in &d.forward_ret_types {
                    forward_ret_types
                        .entry(*k)
                        .or_default()
                        .extend(v.iter().cloned());
                }
                indirect_slot_called.extend(d.indirect_slot_called.iter().cloned());
                indirect_slot_ret_used.extend(d.indirect_slot_ret_used.iter().cloned());
                for (k, &w) in &d.indirect_slot_ret_width {
                    indirect_slot_ret_width
                        .entry(k.clone())
                        .and_modify(|cur| *cur = (*cur).max(w))
                        .or_insert(w);
                }
                unknown_slot_ret_used.extend(d.unknown_slot_ret_used.iter().copied());
            }

            let mut next_changed_vas: HashSet<u64> = HashSet::new();

            if round == 0
                && !devirt_candidates.is_empty()
                && let Some(skel) = skeleton
            {
                let mut to_revert = Vec::new();
                for &va in &devirt_candidates {
                    let owner_ty = JavaType::Object(owner_by_va[&va].clone());
                    if let Some(args) = devirt_arg0_types.get(&va) {
                        let mut compatible_count = 0usize;
                        let mut incompatible_count = 0usize;
                        for aty in args {
                            if matches!(aty, JavaType::Float | JavaType::Double) {
                                incompatible_count += 1;
                            } else if *aty == JavaType::Null
                                || *aty == JavaType::Object("java/lang/Object".to_string())
                            {
                                continue;
                            } else if aty.is_reference() {
                                if skel.is_subtype(aty, &owner_ty)
                                    || skel.is_subtype(&owner_ty, aty)
                                {
                                    compatible_count += 1;
                                } else {
                                    incompatible_count += 1;
                                }
                            }
                        }
                        if incompatible_count > 0 && compatible_count < incompatible_count {
                            to_revert.push(va);
                        }
                    }
                }
                for va in to_revert {
                    devirt_candidates.remove(&va);
                    non_static_owner_by_va.remove(&va);
                    if let Some(cfg) = cfgs.get(&va) {
                        let (st_params, mut st_ret) =
                            Self::infer_from_callee(cfg, param_regs, fp_regs, abi, true, false);
                        if st_ret == JavaType::Void
                            && let Some(call_ret) =
                                Self::infer_return_type_with_sigs(cfg, abi, ctx, &snapshot)
                        {
                            st_ret = call_ret;
                        }
                        sigs.insert(va, MethodSignature::new(st_params, st_ret, true));
                        next_changed_vas.insert(va);
                        changed = true;
                    }
                }
                if changed {
                    changed_vas = next_changed_vas;
                    continue;
                }
            }

            let mut group_has_caller: HashSet<usize> = HashSet::new();
            let mut group_ret_used: HashSet<usize> = HashSet::new();
            let mut group_ret_width: HashMap<usize, u16> = HashMap::new();
            for (gid, members) in vtable_slot_groups.iter().enumerate() {
                for &va in members {
                    if callee_has_direct_caller.contains(&va) {
                        group_has_caller.insert(gid);
                    }
                    if call_ret_used.contains(&va) {
                        group_ret_used.insert(gid);
                        let w = call_ret_use_width.get(&va).copied().unwrap_or(32);
                        group_ret_width
                            .entry(gid)
                            .and_modify(|cur| *cur = (*cur).max(w))
                            .or_insert(w);
                    }
                }
            }
            for (owner_cls, slot) in &indirect_slot_called {
                if let Some(gids) = owner_slot_to_groups.get(&(owner_cls.clone(), *slot)) {
                    for &gid in gids {
                        group_has_caller.insert(gid);
                    }
                }
            }
            for (owner_cls, slot) in &indirect_slot_ret_used {
                let w = indirect_slot_ret_width
                    .get(&(owner_cls.clone(), *slot))
                    .copied()
                    .unwrap_or(32);
                if let Some(gids) = owner_slot_to_groups.get(&(owner_cls.clone(), *slot)) {
                    for &gid in gids {
                        group_has_caller.insert(gid);
                        group_ret_used.insert(gid);
                        group_ret_width
                            .entry(gid)
                            .and_modify(|cur| *cur = (*cur).max(w))
                            .or_insert(w);
                    }
                }
            }
            let _ = &unknown_slot_ret_used;

            for &m in methods {
                let va = m.get_start_va();
                if pinned_sigs.contains(&va) {
                    continue;
                }
                let Some(cur_sig) = snapshot.get(&va) else {
                    continue;
                };
                let is_init = m.get_method_name() == "<init>";
                let is_app_factory = app_factories.contains_key(&va);
                let mut new_params = cur_sig.get_params().to_vec();
                let mut updated = false;

                for (pi, pty) in new_params.iter_mut().enumerate() {
                    if let Some(observed) = call_arg_types.get(&(va, pi))
                        && let Some(merged) = Self::merge_call_arg_types(observed, skeleton)
                    {
                        let next = Self::refine_param_type(pty, &merged, skeleton);
                        if next != *pty {
                            *pty = next;
                            updated = true;
                        }
                    }
                }

                let mut new_ret = cur_sig.get_return_type().clone();
                if !is_init && !is_app_factory {
                    let is_vtable = vtable_targets.contains_key(&va);
                    let vtable_void_by_group = va_to_vtable_group.get(&va).is_some_and(|&gid| {
                        let any_pinned = vtable_slot_groups[gid]
                            .iter()
                            .any(|mva| pinned_sigs.contains(mva));
                        !any_pinned
                            && group_has_caller.contains(&gid)
                            && !group_ret_used.contains(&gid)
                    });
                    if vtable_void_by_group
                        || (!is_vtable
                            && callee_has_direct_caller.contains(&va)
                            && !call_ret_used.contains(&va))
                    {
                        if new_ret != JavaType::Void {
                            new_ret = JavaType::Void;
                            updated = true;
                        }
                    } else if !va_to_vtable_group
                        .get(&va)
                        .is_some_and(|&gid| vtable_slot_groups[gid].len() >= 2 && round >= 1)
                    {
                        if let Some(fwd) = forward_ret_types.get(&va)
                            && let Some(ref_ret) = Self::merge_ref_types(fwd, skeleton)
                            && (matches!(new_ret, JavaType::Void | JavaType::Long)
                                || new_ret == JavaType::Object("java/lang/Object".to_string()))
                            && ref_ret != new_ret
                        {
                            new_ret = ref_ret;
                            updated = true;
                        }
                        if let Some(expected) = call_ret_expected_types.get(&va)
                            && let Some(exp_ty) = Self::merge_ref_types(expected, skeleton)
                            && (new_ret == JavaType::Long
                                || new_ret == JavaType::Object("java/lang/Object".to_string())
                                || (new_ret == JavaType::Void && call_ret_used.contains(&va)))
                            && exp_ty != new_ret
                        {
                            new_ret = exp_ty;
                            updated = true;
                        }
                        if matches!(new_ret, JavaType::Void | JavaType::Long)
                            && let Some(cfg) = cfgs.get(&va)
                            && let Some(inferred_ret) =
                                Self::infer_return_type_with_sigs(cfg, abi, ctx, &snapshot)
                        {
                            let better = Self::prefer_specific(&new_ret, &inferred_ret);
                            if better != new_ret
                                && (!new_ret.is_reference() || better.is_reference())
                            {
                                new_ret = better;
                                updated = true;
                            }
                        }
                        let is_ret_used = call_ret_used.contains(&va)
                            || va_to_vtable_group
                                .get(&va)
                                .is_some_and(|gid| group_ret_used.contains(gid));
                        if new_ret == JavaType::Void && is_ret_used {
                            let w = call_ret_use_width
                                .get(&va)
                                .copied()
                                .or_else(|| {
                                    va_to_vtable_group
                                        .get(&va)
                                        .and_then(|gid| group_ret_width.get(gid).copied())
                                })
                                .unwrap_or(32);
                            new_ret = if w <= 32 {
                                JavaType::Int
                            } else {
                                JavaType::Long
                            };
                            updated = true;
                        }
                    }
                }

                if updated {
                    sigs.insert(
                        va,
                        MethodSignature::new(new_params, new_ret, cur_sig.is_static()),
                    );
                    next_changed_vas.insert(va);
                    changed = true;
                }
            }

            if Self::unify_vtable_group_signatures(
                &vtable_slot_groups,
                &pinned_sigs,
                &group_has_caller,
                &group_ret_used,
                cfgs,
                abi,
                ctx,
                skeleton,
                &mut sigs,
                &mut next_changed_vas,
            ) {
                changed = true;
            }

            if !changed {
                break;
            }
            changed_vas = next_changed_vas;
        }

        sigs
    }

    pub fn infer_from_callee(
        cfg: &MachineCfg,
        param_regs: &[RegId],
        fp_regs: &[RegId],
        abi: &dyn TargetAbi,
        is_static: bool,
        is_init: bool,
    ) -> (Vec<JavaType>, JavaType) {
        let blocks = cfg.get_blocks();
        let n = blocks.len();
        if n == 0 {
            return (Vec::new(), JavaType::Void);
        }

        let heap_reg = abi.get_heap_base_register();
        let mut param_mask = 0u64;
        for &r in param_regs.iter().chain(fp_regs.iter()) {
            param_mask |= r.bit();
        }
        let call_clobber_mask = param_mask | abi.get_int_return_register().bit();

        let mut must_written_in: Vec<Option<u64>> = vec![None; n];
        let mut dirty = vec![false; n];
        must_written_in[0] = Some(0u64);
        dirty[0] = true;

        let mut rounds = 0usize;
        while rounds < 24 {
            let mut any_dirty = false;
            rounds += 1;
            for blk in blocks {
                if !dirty[blk.id] {
                    continue;
                }
                dirty[blk.id] = false;
                let Some(mut written) = must_written_in[blk.id] else {
                    continue;
                };
                if let Some(ref alloc) = blk.tlab_alloc {
                    for ins in &alloc.pre_instrs {
                        Self::step_must_written(ins, call_clobber_mask, abi, &mut written);
                    }
                    written |= alloc.dst_reg.bit();
                    for &cr in &alloc.clobbered_regs {
                        written |= cr.bit();
                    }
                    for (pidx, ins) in alloc.post_instrs.iter().enumerate() {
                        for ea in &alloc.extra_allocs {
                            if ea.post_idx == pidx {
                                written |= ea.dst_reg.bit();
                            }
                        }
                        Self::step_must_written(ins, call_clobber_mask, abi, &mut written);
                    }
                    for ea in &alloc.extra_allocs {
                        if ea.post_idx >= alloc.post_instrs.len() {
                            written |= ea.dst_reg.bit();
                        }
                    }
                } else {
                    for ins in &blk.instructions {
                        Self::step_must_written(ins, call_clobber_mask, abi, &mut written);
                    }
                }
                for &succ in &blk.successors {
                    match &mut must_written_in[succ] {
                        None => {
                            must_written_in[succ] = Some(written);
                            dirty[succ] = true;
                            any_dirty = true;
                        }
                        Some(existing) => {
                            let next = *existing & written;
                            if next != *existing {
                                *existing = next;
                                dirty[succ] = true;
                                any_dirty = true;
                            }
                        }
                    }
                }
            }
            if !any_dirty {
                break;
            }
        }

        let mut read_before_write: HashMap<RegId, JavaType> = HashMap::new();
        for blk in blocks {
            let Some(mut written) = must_written_in[blk.id] else {
                continue;
            };
            if let Some(ref alloc) = blk.tlab_alloc {
                for ins in &alloc.pre_instrs {
                    Self::step_read_before_write(
                        ins,
                        call_clobber_mask,
                        param_mask,
                        heap_reg,
                        abi,
                        &mut written,
                        &mut read_before_write,
                    );
                }
                if let Some(lreg) = alloc.length_reg {
                    let b = lreg.bit();
                    if (param_mask & b) != 0 && (written & b) == 0 {
                        read_before_write
                            .entry(lreg)
                            .and_modify(|cur| *cur = Self::prefer_specific(cur, &JavaType::Int))
                            .or_insert(JavaType::Int);
                    }
                }
                written |= alloc.dst_reg.bit();
                for &cr in &alloc.clobbered_regs {
                    written |= cr.bit();
                }
                for (pidx, ins) in alloc.post_instrs.iter().enumerate() {
                    for ea in &alloc.extra_allocs {
                        if ea.post_idx == pidx {
                            if let Some(elr) = ea.length_reg {
                                let b = elr.bit();
                                if (param_mask & b) != 0 && (written & b) == 0 {
                                    read_before_write
                                        .entry(elr)
                                        .and_modify(|cur| {
                                            *cur = Self::prefer_specific(cur, &JavaType::Int)
                                        })
                                        .or_insert(JavaType::Int);
                                }
                            }
                            written |= ea.dst_reg.bit();
                        }
                    }
                    Self::step_read_before_write(
                        ins,
                        call_clobber_mask,
                        param_mask,
                        heap_reg,
                        abi,
                        &mut written,
                        &mut read_before_write,
                    );
                }
                for ea in &alloc.extra_allocs {
                    if ea.post_idx >= alloc.post_instrs.len() {
                        if let Some(elr) = ea.length_reg {
                            let b = elr.bit();
                            if (param_mask & b) != 0 && (written & b) == 0 {
                                read_before_write
                                    .entry(elr)
                                    .and_modify(|cur| {
                                        *cur = Self::prefer_specific(cur, &JavaType::Int)
                                    })
                                    .or_insert(JavaType::Int);
                            }
                        }
                        written |= ea.dst_reg.bit();
                    }
                }
                continue;
            }
            for ins in &blk.instructions {
                Self::step_read_before_write(
                    ins,
                    call_clobber_mask,
                    param_mask,
                    heap_reg,
                    abi,
                    &mut written,
                    &mut read_before_write,
                );
            }
        }

        let mut max_int_idx: Option<usize> = None;
        for (idx, &reg) in param_regs.iter().enumerate() {
            if read_before_write.contains_key(&reg) {
                max_int_idx = Some(idx);
            }
        }

        let mut params = Vec::new();
        if let Some(max_idx) = max_int_idx {
            let start_idx = if is_static { 0 } else { 1 };
            if max_idx >= start_idx {
                for &reg in &param_regs[start_idx..=max_idx] {
                    let ty = read_before_write
                        .get(&reg)
                        .cloned()
                        .unwrap_or(JavaType::Int);
                    params.push(if ty == JavaType::Unknown {
                        JavaType::Int
                    } else {
                        ty
                    });
                }
            }
        }
        let mut max_fp_idx: Option<usize> = None;
        for (idx, &reg) in fp_regs.iter().enumerate() {
            if read_before_write.contains_key(&reg) {
                max_fp_idx = Some(idx);
            }
        }
        if let Some(max_fp) = max_fp_idx {
            for &reg in &fp_regs[0..=max_fp] {
                let ty = read_before_write
                    .get(&reg)
                    .cloned()
                    .unwrap_or(JavaType::Double);
                params.push(ty);
            }
        }

        let ret_type = if is_init {
            JavaType::Void
        } else {
            Self::infer_return_type(cfg, abi)
        };

        (params, ret_type)
    }

    fn callee_uses_rdx_as_owner_this(
        cfg: &MachineCfg,
        owner_internal: &str,
        param_regs: &[RegId],
        abi: &dyn TargetAbi,
        skeleton: &FieldSkeleton,
        non_static_owner_by_va: &HashMap<u64, String>,
    ) -> bool {
        let blocks = cfg.get_blocks();
        let n = blocks.len();
        if n == 0 {
            return false;
        }
        let min_inst_size = skeleton.get_min_concrete_instance_size(owner_internal);
        let heap_reg = abi.get_heap_base_register();
        let rdx = param_regs[0];
        let owner_ty = JavaType::Object(owner_internal.to_string());

        let mut in_locs: Vec<Option<HashSet<ThisLoc>>> = vec![None; n];
        let mut dirty = vec![false; n];
        let mut init_set = HashSet::new();
        init_set.insert(ThisLoc::Reg(rdx));
        in_locs[0] = Some(init_set);
        dirty[0] = true;

        let mut saw_deref = false;
        let mut saw_null_check = false;

        for _ in 0..24 {
            let mut changed = false;
            for blk in blocks {
                if !dirty[blk.id] {
                    continue;
                }
                dirty[blk.id] = false;
                let Some(mut cur) = in_locs[blk.id].clone() else {
                    continue;
                };
                if cur.is_empty() {
                    continue;
                }
                if let Some(ref alloc) = blk.tlab_alloc {
                    for ins in &alloc.pre_instrs {
                        Self::step_this_loc_ins(
                            ins,
                            rdx,
                            heap_reg,
                            abi,
                            owner_internal,
                            &owner_ty,
                            min_inst_size,
                            skeleton,
                            non_static_owner_by_va,
                            &mut cur,
                            &mut saw_deref,
                            &mut saw_null_check,
                        );
                    }
                    cur.remove(&ThisLoc::Reg(alloc.dst_reg));
                    for &cr in &alloc.clobbered_regs {
                        cur.remove(&ThisLoc::Reg(cr));
                    }
                    for (pidx, ins) in alloc.post_instrs.iter().enumerate() {
                        for ea in &alloc.extra_allocs {
                            if ea.post_idx == pidx {
                                cur.remove(&ThisLoc::Reg(ea.dst_reg));
                            }
                        }
                        Self::step_this_loc_ins(
                            ins,
                            rdx,
                            heap_reg,
                            abi,
                            owner_internal,
                            &owner_ty,
                            min_inst_size,
                            skeleton,
                            non_static_owner_by_va,
                            &mut cur,
                            &mut saw_deref,
                            &mut saw_null_check,
                        );
                    }
                    for ea in &alloc.extra_allocs {
                        if ea.post_idx >= alloc.post_instrs.len() {
                            cur.remove(&ThisLoc::Reg(ea.dst_reg));
                        }
                    }
                    for &(disp, _, _) in &alloc.extra_spills {
                        cur.remove(&ThisLoc::Stack(disp));
                    }
                } else {
                    for ins in &blk.instructions {
                        Self::step_this_loc_ins(
                            ins,
                            rdx,
                            heap_reg,
                            abi,
                            owner_internal,
                            &owner_ty,
                            min_inst_size,
                            skeleton,
                            non_static_owner_by_va,
                            &mut cur,
                            &mut saw_deref,
                            &mut saw_null_check,
                        );
                    }
                }
                for &succ in &blk.successors {
                    match &mut in_locs[succ] {
                        None => {
                            in_locs[succ] = Some(cur.clone());
                            dirty[succ] = true;
                            changed = true;
                        }
                        Some(existing) => {
                            let before = existing.len();
                            existing.retain(|loc| cur.contains(loc));
                            if existing.len() != before {
                                dirty[succ] = true;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        saw_deref && !saw_null_check
    }

    #[allow(clippy::too_many_arguments)]
    fn step_this_loc_ins(
        ins: &g2b_arch::DecodedInstruction,
        rdx: RegId,
        heap_reg: RegId,
        abi: &dyn TargetAbi,
        owner_internal: &str,
        owner_ty: &JavaType,
        min_inst_size: Option<usize>,
        skeleton: &FieldSkeleton,
        non_static_owner_by_va: &HashMap<u64, String>,
        cur: &mut HashSet<ThisLoc>,
        saw_deref: &mut bool,
        saw_null_check: &mut bool,
    ) {
        if Self::is_prologue_ins(ins, abi) {
            return;
        }
        let ops = ins.get_operands();
        match ins.get_op() {
            OpKind::Cmp => {
                let checks_heap = ops
                    .iter()
                    .any(|o| matches!(o, Operand::Reg { reg, .. } if *reg == heap_reg));
                let checks_this = ops.iter().any(
                    |o| matches!(o, Operand::Reg { reg, .. } if cur.contains(&ThisLoc::Reg(*reg))),
                );
                if checks_heap && checks_this && !*saw_deref {
                    *saw_null_check = true;
                }
            }
            OpKind::Test => {
                if let [Operand::Reg { reg: a, .. }, Operand::Reg { reg: b, .. }] = ops
                    && a == b
                    && cur.contains(&ThisLoc::Reg(*a))
                    && !*saw_deref
                {
                    *saw_null_check = true;
                }
            }
            OpKind::Call => {
                if let Some(Operand::BranchTarget(target)) = ops.first()
                    && cur.contains(&ThisLoc::Reg(rdx))
                    && let Some(target_owner) = non_static_owner_by_va.get(target)
                {
                    let target_ty = JavaType::Object(target_owner.clone());
                    if skeleton.is_subtype(owner_ty, &target_ty) {
                        *saw_deref = true;
                    }
                }
                for &vr in Self::volatile_regs() {
                    cur.remove(&ThisLoc::Reg(vr));
                }
            }
            OpKind::Mov => match ops {
                [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Reg { reg: src, .. },
                ] => {
                    if *width_bits == 64 && cur.contains(&ThisLoc::Reg(*src)) {
                        cur.insert(ThisLoc::Reg(*dst));
                    } else {
                        cur.remove(&ThisLoc::Reg(*dst));
                    }
                }
                [Operand::Mem(m), Operand::Reg { reg: src, .. }]
                    if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() =>
                {
                    if cur.contains(&ThisLoc::Reg(*src)) {
                        cur.insert(ThisLoc::Stack(m.get_displacement()));
                    } else {
                        cur.remove(&ThisLoc::Stack(m.get_displacement()));
                    }
                }
                [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Mem(m),
                ] if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() => {
                    if *width_bits == 64 && cur.contains(&ThisLoc::Stack(m.get_displacement())) {
                        cur.insert(ThisLoc::Reg(*dst));
                    } else {
                        cur.remove(&ThisLoc::Reg(*dst));
                    }
                }
                _ => {
                    for op in ops {
                        if let Operand::Mem(m) = op
                            && let Some(base) = m.get_base()
                            && cur.contains(&ThisLoc::Reg(base))
                            && m.get_index().is_none()
                        {
                            let disp = m.get_displacement();
                            if disp == 0 && m.get_size_bytes() == 4 {
                                if min_inst_size.is_some() {
                                    *saw_deref = true;
                                }
                            } else if disp >= 4 {
                                let off = disp as usize;
                                let is_ref = skeleton
                                    .is_known_reference_offset(owner_internal, off)
                                    == Some(true);
                                let in_bounds = min_inst_size.is_some_and(|sz| off < sz);
                                if is_ref || in_bounds {
                                    *saw_deref = true;
                                }
                            }
                        }
                    }
                    let (_, wdst) = Self::classify_operand_rw(ins.get_op(), ops);
                    if let Some(d) = wdst {
                        cur.remove(&ThisLoc::Reg(d));
                    }
                }
            },
            _ => {
                for op in ops {
                    if let Operand::Mem(m) = op
                        && let Some(base) = m.get_base()
                        && cur.contains(&ThisLoc::Reg(base))
                        && m.get_index().is_none()
                        && m.get_displacement() >= 4
                    {
                        let off = m.get_displacement() as usize;
                        let is_ref =
                            skeleton.is_known_reference_offset(owner_internal, off) == Some(true);
                        let in_bounds = min_inst_size.is_some_and(|sz| off < sz);
                        if is_ref || in_bounds {
                            *saw_deref = true;
                        }
                    }
                }
                let (_, wdst) = Self::classify_operand_rw(ins.get_op(), ops);
                if let Some(d) = wdst {
                    cur.remove(&ThisLoc::Reg(d));
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn analyze_caller_cfg(
        caller_va: u64,
        caller_owner: &str,
        cfg: &MachineCfg,
        preds: &[Vec<usize>],
        rpo: &[usize],
        caller_sig: &MethodSignature,
        param_regs: &[RegId],
        fp_regs: &[RegId],
        abi: &dyn TargetAbi,
        ctx: SignatureContext<'_>,
        skeleton: Option<&FieldSkeleton>,
        snapshot: &HashMap<u64, MethodSignature>,
        devirt_candidates: &HashSet<u64>,
        call_arg_types: &mut HashMap<(u64, usize), Vec<JavaType>>,
        devirt_arg0_types: &mut HashMap<u64, Vec<JavaType>>,
        callee_has_direct_caller: &mut HashSet<u64>,
        call_ret_used: &mut HashSet<u64>,
        call_ret_use_width: &mut HashMap<u64, u16>,
        call_ret_expected_types: &mut HashMap<u64, Vec<JavaType>>,
        forward_ret_types: &mut HashMap<u64, Vec<JavaType>>,
        indirect_slot_called: &mut HashSet<(String, usize)>,
        indirect_slot_ret_used: &mut HashSet<(String, usize)>,
        indirect_slot_ret_width: &mut HashMap<(String, usize), u16>,
        unknown_slot_ret_used: &mut HashSet<usize>,
    ) {
        let blocks = cfg.get_blocks();
        let n = blocks.len();
        if n == 0 {
            return;
        }
        let heap_reg = abi.get_heap_base_register();
        let ret_reg = abi.get_int_return_register();
        let fp_ret_reg = abi.get_float_return_register();

        let mut init_regs = RegTypeMap::default();
        if !caller_sig.is_static()
            && let Some(&this_reg) = param_regs.first()
        {
            init_regs.insert(this_reg, JavaType::Object(caller_owner.to_string()));
        }
        let mut int_i = if caller_sig.is_static() { 0 } else { 1 };
        let mut fp_i = 0usize;
        for ty in caller_sig.get_params() {
            if matches!(ty, JavaType::Float | JavaType::Double) {
                if let Some(&reg) = fp_regs.get(fp_i) {
                    init_regs.insert(reg, ty.clone());
                    fp_i += 1;
                }
            } else if let Some(&reg) = param_regs.get(int_i) {
                init_regs.insert(reg, ty.clone());
                int_i += 1;
            }
        }

        let _ = preds;
        let mut block_reg_in: Vec<Option<RegTypeMap>> = vec![None; n];
        let mut block_stk_in: Vec<Option<HashMap<i64, Rc<JavaType>>>> = vec![None; n];
        let mut dirty = vec![false; n];
        block_reg_in[0] = Some(init_regs);
        block_stk_in[0] = Some(HashMap::new());
        dirty[0] = true;
        let thr_rc = Rc::new(JavaType::Object("java/lang/Throwable".to_string()));

        for _ in 0..24 {
            let mut any_changed = false;
            for &i in rpo {
                if !dirty[i] {
                    continue;
                }
                dirty[i] = false;
                let Some(mut reg_types) = block_reg_in[i].clone() else {
                    continue;
                };
                let mut stack_types = block_stk_in[i].clone().unwrap_or_default();

                Self::transfer_block_types(
                    &blocks[i],
                    &mut reg_types,
                    &mut stack_types,
                    None,
                    None,
                    heap_reg,
                    ret_reg,
                    fp_ret_reg,
                    ctx,
                    skeleton,
                    snapshot,
                );

                for &s in &blocks[i].successors {
                    let mut succ_changed = false;
                    match &mut block_reg_in[s] {
                        None => {
                            block_reg_in[s] = Some(reg_types.clone());
                            succ_changed = true;
                        }
                        Some(existing) => {
                            if existing.intersect_with(&reg_types, skeleton) {
                                succ_changed = true;
                            }
                        }
                    }
                    match &mut block_stk_in[s] {
                        None => {
                            block_stk_in[s] = Some(stack_types.clone());
                            succ_changed = true;
                        }
                        Some(existing) => {
                            if !existing.is_empty() {
                                if stack_types.is_empty() {
                                    existing.clear();
                                    succ_changed = true;
                                } else {
                                    let mut stk_mod = false;
                                    existing.retain(|k, v| {
                                        if let Some(pv) = stack_types.get(k) {
                                            if Rc::ptr_eq(v, pv) || **v == **pv {
                                                return true;
                                            }
                                            if let Some(j) = Self::join_flow_type(v, pv, skeleton) {
                                                if j != **v {
                                                    *v = Rc::new(j);
                                                    stk_mod = true;
                                                }
                                                return true;
                                            }
                                        }
                                        stk_mod = true;
                                        false
                                    });
                                    if stk_mod {
                                        succ_changed = true;
                                    }
                                }
                            }
                        }
                    }
                    if succ_changed {
                        dirty[s] = true;
                        any_changed = true;
                    }
                }

                for &eh in &blocks[i].exception_targets {
                    let mut eh_changed = false;
                    if block_reg_in[eh].is_none() {
                        let mut eh_r = RegTypeMap::default();
                        eh_r.insert_rc(ret_reg, Rc::clone(&thr_rc));
                        block_reg_in[eh] = Some(eh_r);
                        eh_changed = true;
                    }
                    match &mut block_stk_in[eh] {
                        None => {
                            block_stk_in[eh] = Some(stack_types.clone());
                            eh_changed = true;
                        }
                        Some(existing) => {
                            if !existing.is_empty() {
                                if stack_types.is_empty() {
                                    existing.clear();
                                    eh_changed = true;
                                } else {
                                    let mut stk_mod = false;
                                    existing.retain(|k, v| {
                                        if let Some(pv) = stack_types.get(k) {
                                            if Rc::ptr_eq(v, pv) || **v == **pv {
                                                return true;
                                            }
                                            if let Some(j) = Self::join_flow_type(v, pv, skeleton) {
                                                if j != **v {
                                                    *v = Rc::new(j);
                                                    stk_mod = true;
                                                }
                                                return true;
                                            }
                                        }
                                        stk_mod = true;
                                        false
                                    });
                                    if stk_mod {
                                        eh_changed = true;
                                    }
                                }
                            }
                        }
                    }
                    if eh_changed {
                        dirty[eh] = true;
                        any_changed = true;
                    }
                }
            }
            if !any_changed {
                break;
            }
        }

        let vtable_base = ctx.meta.get_vtable_base_offset() as i64;
        let caller_is_void = *caller_sig.get_return_type() == JavaType::Void;
        for i in 0..n {
            let blk = &blocks[i];
            let mut reg_types = block_reg_in[i].clone().unwrap_or_default();
            let mut stack_types = block_stk_in[i].clone().unwrap_or_default();
            let mut reg_call_ret: HashMap<RegId, u64> = HashMap::new();
            let mut stack_call_ret: HashMap<i64, u64> = HashMap::new();
            let mut reg_hub_owner: HashMap<RegId, String> = HashMap::new();
            let mut reg_vtable_call: HashMap<RegId, (String, usize)> = HashMap::new();
            let mut stack_vtable_call: HashMap<i64, (String, usize)> = HashMap::new();

            if blk.tlab_alloc.is_some() {
                continue;
            }

            for (idx, ins) in blk.instructions.iter().enumerate() {
                let ops = ins.get_operands();

                match ins.get_op() {
                    OpKind::Cmp => {
                        let checks_heap = ops
                            .iter()
                            .any(|o| matches!(o, Operand::Reg { reg, .. } if *reg == heap_reg));
                        if checks_heap {
                            for o in ops {
                                if let Operand::Reg { reg, .. } = o
                                    && *reg != heap_reg
                                    && let Some(&prev_va) = reg_call_ret.get(reg)
                                {
                                    call_ret_expected_types
                                        .entry(prev_va)
                                        .or_default()
                                        .push(JavaType::Object("java/lang/Object".to_string()));
                                }
                            }
                        }
                    }
                    OpKind::Sub => {
                        if let [Operand::Reg { reg: dst, .. }, Operand::Reg { reg: src, .. }] = ops
                            && *src == heap_reg
                            && let Some(&prev_va) = reg_call_ret.get(dst)
                        {
                            call_ret_expected_types
                                .entry(prev_va)
                                .or_default()
                                .push(JavaType::Object("java/lang/Object".to_string()));
                        }
                    }
                    OpKind::Ret => {
                        if let Some(rty) = reg_types.get(&ret_reg)
                            && rty.is_reference()
                            && *rty != JavaType::Null
                        {
                            forward_ret_types
                                .entry(caller_va)
                                .or_default()
                                .push(rty.clone());
                        }
                    }
                    OpKind::Call => {
                        if let Some(Operand::BranchTarget(target)) = ops.first() {
                            if let Some(callee_sig) = snapshot.get(target) {
                                callee_has_direct_caller.insert(*target);
                                if devirt_candidates.contains(target)
                                    && let Some(arg0_ty) = reg_types.get(&param_regs[0])
                                {
                                    devirt_arg0_types
                                        .entry(*target)
                                        .or_default()
                                        .push(arg0_ty.clone());
                                }
                                let start = if callee_sig.is_static() { 0 } else { 1 };
                                let mut int_i = start;
                                let mut fp_i = 0usize;
                                for (pi, expected_pty) in callee_sig.get_params().iter().enumerate()
                                {
                                    let preg_opt = if matches!(
                                        expected_pty,
                                        JavaType::Float | JavaType::Double
                                    ) {
                                        let r = fp_regs.get(fp_i).copied();
                                        fp_i += 1;
                                        r
                                    } else {
                                        let r = param_regs.get(int_i).copied();
                                        int_i += 1;
                                        r
                                    };
                                    if let Some(preg) = preg_opt {
                                        if let Some(arg_ty) = reg_types.get(&preg) {
                                            call_arg_types
                                                .entry((*target, pi))
                                                .or_default()
                                                .push(arg_ty.clone());
                                        }
                                        if expected_pty.is_reference()
                                            && let Some(&prev_va) = reg_call_ret.get(&preg)
                                        {
                                            call_ret_expected_types
                                                .entry(prev_va)
                                                .or_default()
                                                .push(expected_pty.clone());
                                        }
                                    }
                                }
                                if let Some(use_w) = Self::check_ret_live_after_call(
                                    blocks,
                                    i,
                                    idx,
                                    ret_reg,
                                    fp_ret_reg,
                                    caller_is_void,
                                ) {
                                    call_ret_used.insert(*target);
                                    call_ret_use_width
                                        .entry(*target)
                                        .and_modify(|w| *w = (*w).max(use_w))
                                        .or_insert(use_w);
                                }
                            } else if let Some(callee) =
                                ctx.meta.get_code_info().find_method_at(*target)
                            {
                                let cls = callee.get_class_name();
                                let mname = callee.get_method_name();
                                if ctx.jdk.contains_class(cls) && mname != "<init>" {
                                    let int_hints: Vec<Option<JavaType>> = param_regs
                                        .iter()
                                        .map(|r| reg_types.get(r).cloned())
                                        .collect();
                                    let fp_hints: Vec<Option<JavaType>> =
                                        fp_regs.iter().map(|r| reg_types.get(r).cloned()).collect();
                                    if let Some(jsig) = ctx.jdk.resolve_public_call(
                                        cls, mname, &int_hints, &fp_hints, None, None, None,
                                    ) {
                                        let start = if jsig.is_static() { 0 } else { 1 };
                                        if !jsig.is_static()
                                            && let Some(&prev_va) = reg_call_ret.get(&param_regs[0])
                                        {
                                            call_ret_expected_types
                                                .entry(prev_va)
                                                .or_default()
                                                .push(JavaType::Object(
                                                    jsig.get_owner().to_string(),
                                                ));
                                        }
                                        let mut int_i = start;
                                        for pty in jsig.get_params() {
                                            if matches!(pty, JavaType::Float | JavaType::Double) {
                                                continue;
                                            }
                                            if let Some(&preg) = param_regs.get(int_i)
                                                && pty.is_reference()
                                                && let Some(&prev_va) = reg_call_ret.get(&preg)
                                            {
                                                call_ret_expected_types
                                                    .entry(prev_va)
                                                    .or_default()
                                                    .push(pty.clone());
                                            }
                                            int_i += 1;
                                        }
                                    }
                                }
                            }
                        } else {
                            let vtable_call = match ops.first() {
                                Some(Operand::Reg { reg, .. }) => reg_vtable_call.get(reg).cloned(),
                                Some(Operand::Mem(m))
                                    if m.get_base() == Some(heap_reg)
                                        && m.get_scale() == 8
                                        && m.get_displacement() >= vtable_base
                                        && (m.get_displacement() - vtable_base) % 8 == 0 =>
                                {
                                    let slot = ((m.get_displacement() - vtable_base) / 8) as usize;
                                    let owner = m
                                        .get_index()
                                        .and_then(|ir| reg_hub_owner.get(&ir).cloned())
                                        .unwrap_or_else(|| "java/lang/Object".to_string());
                                    Some((owner, slot))
                                }
                                _ => None,
                            };
                            if let Some((owner_cls, slot)) = vtable_call {
                                let ret_live = Self::check_ret_live_after_call(
                                    blocks,
                                    i,
                                    idx,
                                    ret_reg,
                                    fp_ret_reg,
                                    caller_is_void,
                                );
                                if owner_cls != "java/lang/Object" {
                                    indirect_slot_called.insert((owner_cls.clone(), slot));
                                    if let Some(use_w) = ret_live {
                                        indirect_slot_ret_used.insert((owner_cls.clone(), slot));
                                        indirect_slot_ret_width
                                            .entry((owner_cls, slot))
                                            .and_modify(|w| *w = (*w).max(use_w))
                                            .or_insert(use_w);
                                    }
                                } else if ret_live.is_some() {
                                    unknown_slot_ret_used.insert(slot);
                                }
                            }
                        }
                    }
                    _ => {
                        for o in ops {
                            if let Operand::Mem(m) = o
                                && let Some(base) = m.get_base()
                                && base != RegId::Rsp
                                && base != RegId::Rip
                                && base != heap_reg
                                && base != abi.get_thread_register()
                                && let Some(&prev_va) = reg_call_ret.get(&base)
                            {
                                call_ret_expected_types
                                    .entry(prev_va)
                                    .or_default()
                                    .push(JavaType::Object("java/lang/Object".to_string()));
                            }
                        }
                    }
                }

                Self::step_vtable_tracking(
                    ins,
                    heap_reg,
                    vtable_base,
                    &reg_types,
                    &mut reg_hub_owner,
                    &mut reg_vtable_call,
                    &mut stack_vtable_call,
                );

                Self::step_ins_types(
                    ins,
                    &mut reg_types,
                    &mut stack_types,
                    Some(&mut reg_call_ret),
                    Some(&mut stack_call_ret),
                    heap_reg,
                    ret_reg,
                    fp_ret_reg,
                    ctx,
                    skeleton,
                    snapshot,
                );
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn transfer_block_types(
        blk: &crate::MachineBlock,
        reg_types: &mut RegTypeMap,
        stack_types: &mut HashMap<i64, Rc<JavaType>>,
        mut reg_call_ret: Option<&mut HashMap<RegId, u64>>,
        mut stack_call_ret: Option<&mut HashMap<i64, u64>>,
        heap_reg: RegId,
        ret_reg: RegId,
        fp_ret_reg: RegId,
        ctx: SignatureContext<'_>,
        skeleton: Option<&FieldSkeleton>,
        snapshot: &HashMap<u64, MethodSignature>,
    ) {
        if let Some(ref alloc) = blk.tlab_alloc {
            for ins in &alloc.pre_instrs {
                Self::step_ins_types(
                    ins,
                    reg_types,
                    stack_types,
                    reg_call_ret.as_deref_mut(),
                    stack_call_ret.as_deref_mut(),
                    heap_reg,
                    ret_reg,
                    fp_ret_reg,
                    ctx,
                    skeleton,
                    snapshot,
                );
            }
            reg_types.insert(alloc.dst_reg, alloc.java_type.clone());
            if let Some(rc) = reg_call_ret.as_deref_mut() {
                rc.remove(&alloc.dst_reg);
            }
            for &cr in &alloc.clobbered_regs {
                reg_types.remove(&cr);
                if let Some(rc) = reg_call_ret.as_deref_mut() {
                    rc.remove(&cr);
                }
            }
            for (pidx, ins) in alloc.post_instrs.iter().enumerate() {
                for ea in &alloc.extra_allocs {
                    if ea.post_idx == pidx {
                        reg_types.insert(ea.dst_reg, ea.java_type.clone());
                        if let Some(rc) = reg_call_ret.as_deref_mut() {
                            rc.remove(&ea.dst_reg);
                        }
                    }
                }
                Self::step_ins_types(
                    ins,
                    reg_types,
                    stack_types,
                    reg_call_ret.as_deref_mut(),
                    stack_call_ret.as_deref_mut(),
                    heap_reg,
                    ret_reg,
                    fp_ret_reg,
                    ctx,
                    skeleton,
                    snapshot,
                );
            }
            for ea in &alloc.extra_allocs {
                if ea.post_idx >= alloc.post_instrs.len() {
                    reg_types.insert(ea.dst_reg, ea.java_type.clone());
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        rc.remove(&ea.dst_reg);
                    }
                }
            }
            for &(disp, _, ref sty) in &alloc.extra_spills {
                stack_types.insert(disp, Rc::new(sty.clone()));
                if let Some(sc) = stack_call_ret.as_deref_mut() {
                    sc.remove(&disp);
                }
            }
            return;
        }
        for ins in &blk.instructions {
            Self::step_ins_types(
                ins,
                reg_types,
                stack_types,
                reg_call_ret.as_deref_mut(),
                stack_call_ret.as_deref_mut(),
                heap_reg,
                ret_reg,
                fp_ret_reg,
                ctx,
                skeleton,
                snapshot,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn step_ins_types(
        ins: &g2b_arch::DecodedInstruction,
        reg_types: &mut RegTypeMap,
        stack_types: &mut HashMap<i64, Rc<JavaType>>,
        mut reg_call_ret: Option<&mut HashMap<RegId, u64>>,
        stack_call_ret: Option<&mut HashMap<i64, u64>>,
        heap_reg: RegId,
        ret_reg: RegId,
        fp_ret_reg: RegId,
        ctx: SignatureContext<'_>,
        skeleton: Option<&FieldSkeleton>,
        snapshot: &HashMap<u64, MethodSignature>,
    ) {
        let ops = ins.get_operands();
        match ins.get_op() {
            OpKind::Mov | OpKind::MovZx | OpKind::MovSx => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    src,
                ] = ops
                {
                    let (ty_opt, cr) = match src {
                        Operand::Reg { reg: sreg, .. } => {
                            if *sreg == heap_reg {
                                (Some(Rc::new(JavaType::Null)), None)
                            } else {
                                (
                                    reg_types.get_rc(sreg),
                                    reg_call_ret.as_deref().and_then(|rc| rc.get(sreg).copied()),
                                )
                            }
                        }
                        Operand::Imm(_) => (
                            Some(Rc::new(if *width_bits <= 32 {
                                JavaType::Int
                            } else {
                                JavaType::Long
                            })),
                            None,
                        ),
                        Operand::Mem(m) if m.get_base() == Some(RegId::Rsp) => (
                            stack_types.get(&m.get_displacement()).map(Rc::clone),
                            stack_call_ret
                                .as_deref()
                                .and_then(|sc| sc.get(&m.get_displacement()).copied()),
                        ),
                        Operand::Mem(m) => {
                            let loaded_ty = Self::infer_mem_load_sig_type(
                                m,
                                *width_bits,
                                reg_types,
                                heap_reg,
                                skeleton,
                            );
                            (Some(Rc::new(loaded_ty)), None)
                        }
                        _ => (None, None),
                    };
                    if let Some(ty) = ty_opt {
                        reg_types.insert_rc(*dst, ty);
                    } else {
                        reg_types.remove(dst);
                    }
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        if let Some(c) = cr {
                            rc.insert(*dst, c);
                        } else {
                            rc.remove(dst);
                        }
                    }
                } else if let [Operand::Mem(m), Operand::Reg { reg: src, .. }] = ops
                    && m.get_base() == Some(RegId::Rsp)
                {
                    if let Some(ty) = reg_types.get_rc(src) {
                        stack_types.insert(m.get_displacement(), ty);
                    } else {
                        stack_types.remove(&m.get_displacement());
                    }
                    if let Some(sc) = stack_call_ret {
                        if let Some(&c) = reg_call_ret.as_deref().and_then(|rc| rc.get(src)) {
                            sc.insert(m.get_displacement(), c);
                        } else {
                            sc.remove(&m.get_displacement());
                        }
                    }
                }
            }
            OpKind::Lea => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Mem(m),
                ] = ops
                {
                    let (ty, cr) = if m.get_base() == Some(heap_reg) {
                        if let Some(idx_reg) = m.get_index() {
                            if m.get_scale() == 8 && m.get_displacement() == 0 {
                                let t = match reg_types.get(&idx_reg) {
                                    Some(existing) if existing.is_reference() => existing.clone(),
                                    _ => JavaType::Object("java/lang/Object".to_string()),
                                };
                                (
                                    t,
                                    reg_call_ret
                                        .as_deref()
                                        .and_then(|rc| rc.get(&idx_reg).copied()),
                                )
                            } else {
                                (JavaType::Object("java/lang/Object".to_string()), None)
                            }
                        } else {
                            let off = (m.get_displacement() as usize)
                                .checked_sub(ctx.meta.get_heap().get_start_offset());
                            let t = if let Some(hoff) = off {
                                if let Ok(Some(hub_off)) = ctx.meta.get_heap().read_object_hub(hoff)
                                {
                                    if let Some(hub) = ctx.meta.find_hub_by_offset(hub_off) {
                                        JavaType::from_hub_name(hub.get_name())
                                    } else {
                                        JavaType::Object("java/lang/Object".to_string())
                                    }
                                } else {
                                    JavaType::Object("java/lang/Object".to_string())
                                }
                            } else {
                                JavaType::Object("java/lang/Object".to_string())
                            };
                            (t, None)
                        }
                    } else if m.get_base() == Some(RegId::Rsp) {
                        return;
                    } else {
                        (
                            if *width_bits <= 32 {
                                JavaType::Int
                            } else {
                                JavaType::Long
                            },
                            None,
                        )
                    };
                    reg_types.insert(*dst, ty);
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        if let Some(c) = cr {
                            rc.insert(*dst, c);
                        } else {
                            rc.remove(dst);
                        }
                    }
                }
            }
            OpKind::Sub => {
                if let [
                    Operand::Reg {
                        reg: dst,
                        width_bits,
                    },
                    Operand::Reg { reg: src, .. },
                ] = ops
                {
                    if *src == heap_reg {
                        return;
                    }
                    reg_types.insert(
                        *dst,
                        if *width_bits <= 32 {
                            JavaType::Int
                        } else {
                            JavaType::Long
                        },
                    );
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        rc.remove(dst);
                    }
                } else if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                    && *dst != RegId::Rsp
                {
                    reg_types.insert(
                        *dst,
                        if *width_bits <= 32 {
                            JavaType::Int
                        } else {
                            JavaType::Long
                        },
                    );
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        rc.remove(dst);
                    }
                }
            }
            OpKind::Shr => {
                if let [Operand::Reg { reg: dst, .. }, Operand::Imm(3)] = ops
                    && reg_types.get(dst).is_some_and(|t| t.is_reference())
                {
                    return;
                }
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                {
                    reg_types.insert(
                        *dst,
                        if *width_bits <= 32 {
                            JavaType::Int
                        } else {
                            JavaType::Long
                        },
                    );
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        rc.remove(dst);
                    }
                }
            }
            OpKind::Add
            | OpKind::And
            | OpKind::Or
            | OpKind::Xor
            | OpKind::Shl
            | OpKind::Sar
            | OpKind::IMul
            | OpKind::Neg
            | OpKind::Not
            | OpKind::Inc
            | OpKind::Dec => {
                if let Some(Operand::Reg {
                    reg: dst,
                    width_bits,
                }) = ops.first()
                    && *dst != RegId::Rsp
                {
                    reg_types.insert(
                        *dst,
                        if *width_bits <= 32 {
                            JavaType::Int
                        } else {
                            JavaType::Long
                        },
                    );
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        rc.remove(dst);
                    }
                }
            }
            OpKind::MovSd
            | OpKind::AddSd
            | OpKind::SubSd
            | OpKind::MulSd
            | OpKind::DivSd
            | OpKind::SqrtSd
            | OpKind::CvtSi2Sd
            | OpKind::CvtSs2Sd
            | OpKind::RoundSd => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    reg_types.insert(*dst, JavaType::Double);
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        rc.remove(dst);
                    }
                }
            }
            OpKind::MovSs
            | OpKind::AddSs
            | OpKind::SubSs
            | OpKind::MulSs
            | OpKind::DivSs
            | OpKind::SqrtSs
            | OpKind::CvtSi2Ss
            | OpKind::CvtSd2Ss
            | OpKind::RoundSs => {
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    reg_types.insert(*dst, JavaType::Float);
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        rc.remove(dst);
                    }
                }
            }
            OpKind::Call => {
                let mut ret_ty: Option<JavaType> = None;
                let mut tracked_callee: Option<u64> = None;
                if let Some(Operand::BranchTarget(target)) = ops.first() {
                    if let Some(csig) = snapshot.get(target) {
                        if *csig.get_return_type() != JavaType::Void {
                            ret_ty = Some(csig.get_return_type().clone());
                        }
                        tracked_callee = Some(*target);
                    } else if let Some(callee_ret) =
                        Self::infer_known_runtime_call_ret(*target, ctx)
                    {
                        ret_ty = Some(callee_ret);
                    }
                }
                for &vr in Self::volatile_regs() {
                    reg_types.remove(&vr);
                    if let Some(rc) = reg_call_ret.as_deref_mut() {
                        rc.remove(&vr);
                    }
                }
                if let Some(rty) = ret_ty {
                    if matches!(rty, JavaType::Float | JavaType::Double) {
                        reg_types.insert(fp_ret_reg, rty);
                    } else {
                        reg_types.insert(ret_reg, rty);
                    }
                }
                if let Some(t) = tracked_callee
                    && let Some(rc) = reg_call_ret.as_deref_mut()
                {
                    rc.insert(ret_reg, t);
                }
            }
            _ => {
                let (_, wdst) = Self::classify_operand_rw(ins.get_op(), ops);
                if let Some(d) = wdst
                    && d != RegId::Rsp
                {
                    reg_types.remove(&d);
                    if let Some(rc) = reg_call_ret {
                        rc.remove(&d);
                    }
                }
            }
        }
    }

    fn infer_mem_load_sig_type(
        m: &g2b_arch::MemOperand,
        width_bits: u16,
        reg_types: &RegTypeMap,
        heap_reg: RegId,
        skeleton: Option<&FieldSkeleton>,
    ) -> JavaType {
        let (obj_reg, disp, idx_none) = if m.get_base() == Some(heap_reg) && m.get_scale() == 8 {
            (m.get_index(), m.get_displacement(), true)
        } else {
            (m.get_base(), m.get_displacement(), m.get_index().is_none())
        };
        if let Some(base) = obj_reg {
            match reg_types.get(&base) {
                Some(JavaType::Array(elem)) => {
                    if disp >= 8 || !idx_none {
                        return (**elem).clone();
                    }
                    return JavaType::Int;
                }
                Some(JavaType::Object(cls))
                    if cls != "java/lang/Object"
                        && idx_none
                        && disp >= 4
                        && m.get_size_bytes() == 4 =>
                {
                    if let Some(skel) = skeleton {
                        if let Some(seeded) = skel.get_seeded_ref_field(cls, disp as usize) {
                            return seeded.clone();
                        }
                        if skel.is_known_reference_offset(cls, disp as usize) == Some(true) {
                            return JavaType::Object("java/lang/Object".to_string());
                        }
                    }
                }
                _ => {}
            }
        }
        if width_bits <= 32 {
            JavaType::Int
        } else {
            JavaType::Long
        }
    }

    fn check_ret_live_after_call(
        blocks: &[crate::MachineBlock],
        bid: usize,
        call_idx: usize,
        ret_reg: RegId,
        fp_ret_reg: RegId,
        caller_is_void: bool,
    ) -> Option<u16> {
        let mut visited: HashSet<usize> = HashSet::new();
        Self::check_ret_live_walk(
            blocks,
            bid,
            call_idx + 1,
            ret_reg,
            fp_ret_reg,
            caller_is_void,
            0,
            &mut visited,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_ret_live_walk(
        blocks: &[crate::MachineBlock],
        bid: usize,
        start_idx: usize,
        ret_reg: RegId,
        fp_ret_reg: RegId,
        caller_is_void: bool,
        depth: usize,
        visited: &mut HashSet<usize>,
    ) -> Option<u16> {
        if depth > 4 || (start_idx == 0 && !visited.insert(bid)) {
            return None;
        }
        let blk = &blocks[bid];
        if start_idx == 0
            && let Some(ref alloc) = blk.tlab_alloc
        {
            for ins in &alloc.pre_instrs {
                if let Some(res) =
                    Self::check_ret_live_ins(ins, ret_reg, fp_ret_reg, caller_is_void)
                {
                    return res;
                }
            }
            if alloc.length_reg == Some(ret_reg) {
                return Some(32);
            }
            if alloc.dst_reg == ret_reg || alloc.clobbered_regs.contains(&ret_reg) {
                return None;
            }
            for (pidx, ins) in alloc.post_instrs.iter().enumerate() {
                for ea in &alloc.extra_allocs {
                    if ea.post_idx == pidx {
                        if ea.length_reg == Some(ret_reg) {
                            return Some(32);
                        }
                        if ea.dst_reg == ret_reg {
                            return None;
                        }
                    }
                }
                if let Some(res) =
                    Self::check_ret_live_ins(ins, ret_reg, fp_ret_reg, caller_is_void)
                {
                    return res;
                }
            }
            for ea in &alloc.extra_allocs {
                if ea.post_idx >= alloc.post_instrs.len() {
                    if ea.length_reg == Some(ret_reg) {
                        return Some(32);
                    }
                    if ea.dst_reg == ret_reg {
                        return None;
                    }
                }
            }
            for &succ in &blk.successors {
                if let Some(w) = Self::check_ret_live_walk(
                    blocks,
                    succ,
                    0,
                    ret_reg,
                    fp_ret_reg,
                    caller_is_void,
                    depth + 1,
                    visited,
                ) {
                    return Some(w);
                }
            }
            return None;
        }
        for ins in blk.instructions.iter().skip(start_idx) {
            if let Some(res) = Self::check_ret_live_ins(ins, ret_reg, fp_ret_reg, caller_is_void) {
                return res;
            }
        }
        for &succ in &blk.successors {
            if let Some(w) = Self::check_ret_live_walk(
                blocks,
                succ,
                0,
                ret_reg,
                fp_ret_reg,
                caller_is_void,
                depth + 1,
                visited,
            ) {
                return Some(w);
            }
        }
        None
    }

    fn infer_known_runtime_call_ret(target: u64, ctx: SignatureContext<'_>) -> Option<JavaType> {
        let callee = ctx.meta.get_code_info().find_method_at(target)?;
        let qn = callee.get_qualified_name();
        let cls = callee.get_class_name();
        let mname = callee.get_method_name();
        if (qn.contains("sboutlining.") && qn.contains(".String("))
            || matches!(
                qn.as_str(),
                "com.oracle.svm.enterprise.core.sboutlining.concat.SubstrateStringConcatHelper.newString"
                    | "com.oracle.svm.enterprise.core.sboutlining.concat.SubstrateStringConcatHelper.simpleConcat"
                    | "com.oracle.svm.enterprise.core.sboutlining.concat.SubstrateStringConcatHelper.newStringOf"
                    | "com.oracle.svm.enterprise.core.sboutlining.concat.SubstrateStringConcatHelper.stringOf"
                    | "java.lang.StringConcatHelper.newString"
                    | "java.lang.StringConcatHelper.simpleConcat"
                    | "java.lang.StringLatin1.replace"
                    | "java.lang.StringUTF16.replace"
                    | "com.oracle.svm.core.jdk.SystemPropertiesSupport.getCurrentProperty"
            )
        {
            return Some(JavaType::Object("java/lang/String".to_string()));
        }
        if cls == "com.oracle.svm.core.code.FactoryMethodHolder" {
            if let Some(simple) = mname.split('_').next()
                && let Some(jdk_cls) = ctx.jdk.resolve_simple_jdk_class(simple)
            {
                return Some(JavaType::Object(jdk_cls.to_string()));
            }
            return Some(JavaType::Object("java/lang/Object".to_string()));
        }
        if ctx.jdk.contains_class(cls)
            && mname != "<init>"
            && let Some(jsig) = ctx
                .jdk
                .resolve_public_call(cls, mname, &[], &[], None, None, None)
            && *jsig.get_return_type() != JavaType::Void
        {
            return Some(jsig.get_return_type().clone());
        }
        None
    }

    fn join_flow_type(
        a: &JavaType,
        b: &JavaType,
        skeleton: Option<&FieldSkeleton>,
    ) -> Option<JavaType> {
        if a == b {
            return Some(a.clone());
        }
        if *a == JavaType::Null && b.is_reference() {
            return Some(b.clone());
        }
        if *b == JavaType::Null && a.is_reference() {
            return Some(a.clone());
        }
        if a.is_reference() && b.is_reference() {
            return Some(match skeleton {
                Some(skel) => skel.lca_type(a, b),
                None => a.merge(b),
            });
        }
        None
    }

    fn merge_call_arg_types(
        observed: &[JavaType],
        skeleton: Option<&FieldSkeleton>,
    ) -> Option<JavaType> {
        let mut refs: Vec<JavaType> = Vec::new();
        let mut prims: Vec<JavaType> = Vec::new();
        for t in observed {
            if *t == JavaType::Unknown || *t == JavaType::Void {
                continue;
            }
            if t.is_reference() {
                if *t != JavaType::Null {
                    let pub_t = match skeleton {
                        Some(skel) => skel.to_public_accessible_type(t),
                        None => t.clone(),
                    };
                    refs.push(pub_t);
                }
            } else {
                prims.push(t.clone());
            }
        }
        if !refs.is_empty() && prims.is_empty() {
            let mut acc = refs[0].clone();
            for r in &refs[1..] {
                acc = match skeleton {
                    Some(skel) => skel.lca_type(&acc, r),
                    None => acc.merge(r),
                };
            }
            return Some(acc);
        }
        if refs.is_empty() && !prims.is_empty() {
            let first = &prims[0];
            if prims.iter().all(|p| p == first) {
                return Some(first.clone());
            }
        }
        None
    }

    fn merge_ref_types(
        observed: &[JavaType],
        skeleton: Option<&FieldSkeleton>,
    ) -> Option<JavaType> {
        let mut acc: Option<JavaType> = None;
        for t in observed {
            if !t.is_reference() || *t == JavaType::Null {
                continue;
            }
            let pub_t = match skeleton {
                Some(skel) => skel.to_public_accessible_type(t),
                None => t.clone(),
            };
            acc = Some(match acc {
                None => pub_t,
                Some(prev) => match skeleton {
                    Some(skel) => skel.lca_type(&prev, &pub_t),
                    None => prev.merge(&pub_t),
                },
            });
        }
        acc
    }

    fn refine_param_type(
        cur: &JavaType,
        observed: &JavaType,
        skeleton: Option<&FieldSkeleton>,
    ) -> JavaType {
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        if cur == observed {
            return cur.clone();
        }
        if cur.is_reference() && observed.is_reference() {
            if *cur == obj_ty {
                return observed.clone();
            }
            if *observed == obj_ty {
                return cur.clone();
            }
            return match skeleton {
                Some(skel) => skel.lca_type(cur, observed),
                None => cur.merge(observed),
            };
        }
        Self::prefer_specific(cur, observed)
    }

    fn volatile_regs() -> &'static [RegId] {
        &[
            RegId::Rax,
            RegId::Rcx,
            RegId::Rdx,
            RegId::R8,
            RegId::R9,
            RegId::R10,
            RegId::R11,
            RegId::Xmm0,
            RegId::Xmm1,
            RegId::Xmm2,
            RegId::Xmm3,
            RegId::Xmm4,
            RegId::Xmm5,
        ]
    }

    fn infer_return_type_with_sigs(
        cfg: &MachineCfg,
        abi: &dyn TargetAbi,
        ctx: SignatureContext<'_>,
        sigs: &HashMap<u64, MethodSignature>,
    ) -> Option<JavaType> {
        let blocks = cfg.get_blocks();
        let ret_reg = abi.get_int_return_register();
        let fp_ret_reg = abi.get_float_return_register();
        let heap_reg = abi.get_heap_base_register();
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); blocks.len()];
        for blk in blocks {
            for &s in &blk.successors {
                preds[s].push(blk.id);
            }
        }

        let mut found_ty: Option<JavaType> = None;
        for blk in blocks {
            let ends_with_ret = blk
                .instructions
                .last()
                .is_some_and(|ins| ins.get_op() == OpKind::Ret);
            if !ends_with_ret {
                continue;
            }
            let mut visited: HashSet<(usize, RegId)> = HashSet::new();
            if let Some(ty) = Self::find_ret_call_or_write_backwards(
                blk.id,
                blocks,
                &preds,
                ret_reg,
                fp_ret_reg,
                heap_reg,
                ctx,
                sigs,
                0,
                &mut visited,
            ) {
                found_ty = Some(match found_ty {
                    Some(prev) => Self::prefer_specific(&prev, &ty),
                    None => ty,
                });
            }
        }
        found_ty
    }

    #[allow(clippy::too_many_arguments)]
    fn find_ret_call_or_write_backwards(
        bid: usize,
        blocks: &[crate::MachineBlock],
        preds: &[Vec<usize>],
        mut track_reg: RegId,
        fp_ret_reg: RegId,
        heap_reg: RegId,
        ctx: SignatureContext<'_>,
        sigs: &HashMap<u64, MethodSignature>,
        depth: usize,
        visited: &mut HashSet<(usize, RegId)>,
    ) -> Option<JavaType> {
        if depth > 4 || !visited.insert((bid, track_reg)) {
            return None;
        }
        if let Some(ref alloc) = blocks[bid].tlab_alloc {
            for ea in &alloc.extra_allocs {
                if ea.post_idx >= alloc.post_instrs.len() && ea.dst_reg == track_reg {
                    return Some(ea.java_type.clone());
                }
            }
            for (pidx, ins) in alloc.post_instrs.iter().enumerate().rev() {
                if ins.get_op() == OpKind::XorFp {
                    continue;
                }
                if let Some(res) = Self::step_ret_backwards_ins(
                    ins,
                    &mut track_reg,
                    fp_ret_reg,
                    heap_reg,
                    Some((ctx, sigs)),
                ) {
                    return res;
                }
                for ea in &alloc.extra_allocs {
                    if ea.post_idx == pidx && ea.dst_reg == track_reg {
                        return Some(ea.java_type.clone());
                    }
                }
            }
            if alloc.dst_reg == track_reg {
                return Some(alloc.java_type.clone());
            }
            for ins in alloc.pre_instrs.iter().rev() {
                if let Some(res) = Self::step_ret_backwards_ins(
                    ins,
                    &mut track_reg,
                    fp_ret_reg,
                    heap_reg,
                    Some((ctx, sigs)),
                ) {
                    return res;
                }
            }
            for &p in &preds[bid] {
                if let Some(ty) = Self::find_ret_call_or_write_backwards(
                    p,
                    blocks,
                    preds,
                    track_reg,
                    fp_ret_reg,
                    heap_reg,
                    ctx,
                    sigs,
                    depth + 1,
                    visited,
                ) {
                    return Some(ty);
                }
            }
            return None;
        }
        for ins in blocks[bid].instructions.iter().rev() {
            if let Some(res) = Self::step_ret_backwards_ins(
                ins,
                &mut track_reg,
                fp_ret_reg,
                heap_reg,
                Some((ctx, sigs)),
            ) {
                return res;
            }
        }
        for &p in &preds[bid] {
            if let Some(ty) = Self::find_ret_call_or_write_backwards(
                p,
                blocks,
                preds,
                track_reg,
                fp_ret_reg,
                heap_reg,
                ctx,
                sigs,
                depth + 1,
                visited,
            ) {
                return Some(ty);
            }
        }
        None
    }

    fn infer_return_type(cfg: &MachineCfg, abi: &dyn TargetAbi) -> JavaType {
        let blocks = cfg.get_blocks();
        let ret_reg = abi.get_int_return_register();
        let fp_ret_reg = abi.get_float_return_register();
        let heap_reg = abi.get_heap_base_register();
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); blocks.len()];
        for blk in blocks {
            for &s in &blk.successors {
                preds[s].push(blk.id);
            }
        }

        let mut found_ty: Option<JavaType> = None;
        for blk in blocks {
            let ends_with_ret = blk
                .instructions
                .last()
                .is_some_and(|ins| ins.get_op() == OpKind::Ret);
            if !ends_with_ret {
                continue;
            }
            let mut visited: HashSet<(usize, RegId)> = HashSet::new();
            if let Some(ty) = Self::find_ret_write_backwards(
                blk.id,
                blocks,
                &preds,
                ret_reg,
                fp_ret_reg,
                heap_reg,
                0,
                &mut visited,
            ) {
                found_ty = Some(match found_ty {
                    Some(prev) => Self::prefer_specific(&prev, &ty),
                    None => ty,
                });
            }
        }

        found_ty.unwrap_or(JavaType::Void)
    }

    #[allow(clippy::too_many_arguments)]
    fn find_ret_write_backwards(
        bid: usize,
        blocks: &[crate::MachineBlock],
        preds: &[Vec<usize>],
        mut track_reg: RegId,
        fp_ret_reg: RegId,
        heap_reg: RegId,
        depth: usize,
        visited: &mut HashSet<(usize, RegId)>,
    ) -> Option<JavaType> {
        if depth > 4 || !visited.insert((bid, track_reg)) {
            return None;
        }
        if let Some(ref alloc) = blocks[bid].tlab_alloc {
            for ea in &alloc.extra_allocs {
                if ea.post_idx >= alloc.post_instrs.len() && ea.dst_reg == track_reg {
                    return Some(ea.java_type.clone());
                }
            }
            for (pidx, ins) in alloc.post_instrs.iter().enumerate().rev() {
                if ins.get_op() == OpKind::XorFp {
                    continue;
                }
                if let Some(res) =
                    Self::step_ret_backwards_ins(ins, &mut track_reg, fp_ret_reg, heap_reg, None)
                {
                    return res;
                }
                for ea in &alloc.extra_allocs {
                    if ea.post_idx == pidx && ea.dst_reg == track_reg {
                        return Some(ea.java_type.clone());
                    }
                }
            }
            if alloc.dst_reg == track_reg {
                return Some(alloc.java_type.clone());
            }
            for ins in alloc.pre_instrs.iter().rev() {
                if let Some(res) =
                    Self::step_ret_backwards_ins(ins, &mut track_reg, fp_ret_reg, heap_reg, None)
                {
                    return res;
                }
            }
            for &p in &preds[bid] {
                if let Some(ty) = Self::find_ret_write_backwards(
                    p,
                    blocks,
                    preds,
                    track_reg,
                    fp_ret_reg,
                    heap_reg,
                    depth + 1,
                    visited,
                ) {
                    return Some(ty);
                }
            }
            return None;
        }
        for ins in blocks[bid].instructions.iter().rev() {
            if let Some(res) =
                Self::step_ret_backwards_ins(ins, &mut track_reg, fp_ret_reg, heap_reg, None)
            {
                return res;
            }
        }
        for &p in &preds[bid] {
            if let Some(ty) = Self::find_ret_write_backwards(
                p,
                blocks,
                preds,
                track_reg,
                fp_ret_reg,
                heap_reg,
                depth + 1,
                visited,
            ) {
                return Some(ty);
            }
        }
        None
    }

    fn is_prologue_ins(ins: &g2b_arch::DecodedInstruction, abi: &dyn TargetAbi) -> bool {
        let sp = abi.get_stack_pointer_register();
        let thread = abi.get_thread_register();
        match ins.get_op() {
            OpKind::Lea => matches!(
                ins.get_operands(),
                [Operand::Reg { .. }, Operand::Mem(m)] if m.get_base() == Some(sp)
            ),
            OpKind::Cmp => ins
                .get_operands()
                .iter()
                .any(|op| matches!(op, Operand::Mem(m) if m.get_base() == Some(thread))),
            OpKind::Mov => matches!(
                ins.get_operands(),
                [Operand::Reg { reg, .. }, _] if *reg == sp
            ),
            OpKind::Sub => matches!(
                ins.get_operands(),
                [Operand::Reg { reg, .. }, _] if *reg == sp
            ),
            OpKind::Nop => true,
            _ => false,
        }
    }

    fn classify_operand_rw(op: OpKind, ops: &[Operand]) -> (Vec<Operand>, Option<RegId>) {
        let writes_dst = Self::writes_first_operand(op);
        let reads_dst = matches!(
            op,
            OpKind::Add
                | OpKind::Sub
                | OpKind::Inc
                | OpKind::Dec
                | OpKind::Neg
                | OpKind::Not
                | OpKind::And
                | OpKind::Or
                | OpKind::Xor
                | OpKind::Shl
                | OpKind::Shr
                | OpKind::Sar
                | OpKind::Rol
                | OpKind::Ror
                | OpKind::CMov(_)
        ) || (op == OpKind::IMul && ops.len() <= 2)
            || (matches!(
                op,
                OpKind::AddSd
                    | OpKind::SubSd
                    | OpKind::MulSd
                    | OpKind::DivSd
                    | OpKind::AddSs
                    | OpKind::SubSs
                    | OpKind::MulSs
                    | OpKind::DivSs
            ) && ops.len() == 2);

        let mut reads = Vec::new();
        let mut dst_reg = None;

        for (i, operand) in ops.iter().enumerate() {
            if i == 0 && writes_dst {
                match operand {
                    Operand::Reg { reg, .. } => {
                        if reads_dst {
                            reads.push(*operand);
                        }
                        dst_reg = Some(*reg);
                    }
                    Operand::Mem(_) => {
                        reads.push(*operand);
                    }
                    _ => {}
                }
            } else {
                reads.push(*operand);
            }
        }
        (reads, dst_reg)
    }

    fn writes_first_operand(op: OpKind) -> bool {
        !matches!(
            op,
            OpKind::Cmp
                | OpKind::Test
                | OpKind::UComiSd
                | OpKind::UComiSs
                | OpKind::Jmp
                | OpKind::Jcc(_)
                | OpKind::Call
                | OpKind::Ret
                | OpKind::Push
                | OpKind::Nop
                | OpKind::Trap
                | OpKind::Bt
        )
    }

    fn infer_reg_use_type(
        op: OpKind,
        ops: &[Operand],
        width_bits: u16,
        heap_reg: RegId,
    ) -> JavaType {
        if op == OpKind::Cmp
            && ops
                .iter()
                .any(|o| matches!(o, Operand::Reg { reg: r, .. } if *r == heap_reg))
        {
            return JavaType::Object("java/lang/Object".to_string());
        }
        if width_bits <= 32 {
            JavaType::Int
        } else {
            JavaType::Object("java/lang/Object".to_string())
        }
    }

    fn infer_mem_base_type(disp: i64, has_index: bool, scale: u8) -> JavaType {
        if has_index && disp == 8 {
            match scale {
                1 => JavaType::Array(Box::new(JavaType::Byte)),
                2 => JavaType::Array(Box::new(JavaType::Char)),
                4 => JavaType::Array(Box::new(JavaType::Int)),
                8 => JavaType::Array(Box::new(JavaType::Long)),
                _ => JavaType::Object("java/lang/Object".to_string()),
            }
        } else {
            JavaType::Object("java/lang/Object".to_string())
        }
    }

    fn prefer_specific(a: &JavaType, b: &JavaType) -> JavaType {
        match (a, b) {
            (JavaType::Unknown, x) | (x, JavaType::Unknown) => x.clone(),
            (JavaType::Void, x) if *x != JavaType::Void => x.clone(),
            (JavaType::Long, JavaType::Object(y)) => JavaType::Object(y.clone()),
            (JavaType::Long, JavaType::Array(e)) => JavaType::Array(e.clone()),
            (JavaType::Object(x), JavaType::Array(e))
            | (JavaType::Array(e), JavaType::Object(x))
                if x == "java/lang/Object" =>
            {
                JavaType::Array(e.clone())
            }
            (JavaType::Object(x), JavaType::Object(y)) if x == "java/lang/Object" => {
                JavaType::Object(y.clone())
            }
            (JavaType::Object(x), JavaType::Object(y)) if y == "java/lang/Object" => {
                JavaType::Object(x.clone())
            }
            (JavaType::Array(ae), JavaType::Array(be)) => {
                JavaType::Array(Box::new(Self::prefer_specific(ae, be)))
            }
            (JavaType::Int, JavaType::Object(x)) | (JavaType::Object(x), JavaType::Int)
                if x != "java/lang/Object" =>
            {
                JavaType::Object(x.clone())
            }
            (JavaType::Int, JavaType::Array(e)) | (JavaType::Array(e), JavaType::Int) => {
                JavaType::Array(e.clone())
            }
            _ => a.clone(),
        }
    }

    fn is_self_zeroing_ins(ins: &g2b_arch::DecodedInstruction) -> Option<RegId> {
        let ops = ins.get_operands();
        match ins.get_op() {
            OpKind::Xor | OpKind::Sub => {
                if let [Operand::Reg { reg: a, .. }, Operand::Reg { reg: b, .. }] = ops
                    && a == b
                {
                    return Some(*a);
                }
            }
            OpKind::XorFp
                if ops.len() >= 2 && ops[0] == ops[1] && (ops.len() == 2 || ops[1] == ops[2]) =>
            {
                if let Operand::Reg { reg, .. } = ops[0] {
                    return Some(reg);
                }
            }
            _ => {}
        }
        None
    }

    fn step_must_written(
        ins: &g2b_arch::DecodedInstruction,
        call_clobber_mask: u64,
        abi: &dyn TargetAbi,
        written: &mut u64,
    ) {
        if Self::is_prologue_ins(ins, abi) {
            return;
        }
        if ins.get_op() == OpKind::Call {
            *written |= call_clobber_mask;
            return;
        }
        if let Some(zreg) = Self::is_self_zeroing_ins(ins) {
            *written |= zreg.bit();
            return;
        }
        let (_, write_dst) = Self::classify_operand_rw(ins.get_op(), ins.get_operands());
        if let Some(dst) = write_dst {
            *written |= dst.bit();
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn step_read_before_write(
        ins: &g2b_arch::DecodedInstruction,
        call_clobber_mask: u64,
        param_mask: u64,
        heap_reg: RegId,
        abi: &dyn TargetAbi,
        written: &mut u64,
        read_before_write: &mut HashMap<RegId, JavaType>,
    ) {
        if Self::is_prologue_ins(ins, abi) {
            return;
        }
        if ins.get_op() == OpKind::Call {
            *written |= call_clobber_mask;
            return;
        }
        if let Some(zreg) = Self::is_self_zeroing_ins(ins) {
            *written |= zreg.bit();
            return;
        }
        let ops = ins.get_operands();
        let (reads, write_dst) = Self::classify_operand_rw(ins.get_op(), ops);
        for r in reads {
            match r {
                Operand::Reg { reg, width_bits } => {
                    let b = reg.bit();
                    if (param_mask & b) != 0 && (*written & b) == 0 {
                        let inferred = if reg.is_xmm() {
                            if matches!(
                                ins.get_op(),
                                OpKind::MovSs
                                    | OpKind::AddSs
                                    | OpKind::SubSs
                                    | OpKind::MulSs
                                    | OpKind::DivSs
                                    | OpKind::UComiSs
                                    | OpKind::CvtSs2Sd
                            ) {
                                JavaType::Float
                            } else {
                                JavaType::Double
                            }
                        } else {
                            Self::infer_reg_use_type(ins.get_op(), ops, width_bits, heap_reg)
                        };
                        read_before_write
                            .entry(reg)
                            .and_modify(|cur| *cur = Self::prefer_specific(cur, &inferred))
                            .or_insert(inferred);
                    }
                }
                Operand::Mem(m) => {
                    if let Some(base) = m.get_base() {
                        let b = base.bit();
                        if (param_mask & b) != 0 && (*written & b) == 0 {
                            let inferred = Self::infer_mem_base_type(
                                m.get_displacement(),
                                m.get_index().is_some(),
                                m.get_scale(),
                            );
                            read_before_write
                                .entry(base)
                                .and_modify(|cur| *cur = Self::prefer_specific(cur, &inferred))
                                .or_insert(inferred);
                        }
                    }
                    if let Some(index) = m.get_index() {
                        let b = index.bit();
                        if (param_mask & b) != 0 && (*written & b) == 0 {
                            let inferred = if m.get_base() == Some(heap_reg) && m.get_scale() == 8 {
                                JavaType::Object("java/lang/Object".to_string())
                            } else {
                                JavaType::Int
                            };
                            read_before_write
                                .entry(index)
                                .and_modify(|cur| *cur = Self::prefer_specific(cur, &inferred))
                                .or_insert(inferred);
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(dst) = write_dst {
            *written |= dst.bit();
        }
    }

    fn step_vtable_tracking(
        ins: &g2b_arch::DecodedInstruction,
        heap_reg: RegId,
        vtable_base: i64,
        reg_types: &RegTypeMap,
        reg_hub_owner: &mut HashMap<RegId, String>,
        reg_vtable_call: &mut HashMap<RegId, (String, usize)>,
        stack_vtable_call: &mut HashMap<i64, (String, usize)>,
    ) {
        let ops = ins.get_operands();
        match ins.get_op() {
            OpKind::Mov => match ops {
                [Operand::Reg { reg: dst, .. }, Operand::Reg { reg: src, .. }] => {
                    if let Some(owner) = reg_hub_owner.get(src).cloned() {
                        reg_hub_owner.insert(*dst, owner);
                    } else {
                        reg_hub_owner.remove(dst);
                    }
                    if let Some(vc) = reg_vtable_call.get(src).cloned() {
                        reg_vtable_call.insert(*dst, vc);
                    } else {
                        reg_vtable_call.remove(dst);
                    }
                }
                [Operand::Mem(m), Operand::Reg { reg: src, .. }]
                    if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() =>
                {
                    if let Some(vc) = reg_vtable_call.get(src).cloned() {
                        stack_vtable_call.insert(m.get_displacement(), vc);
                    } else {
                        stack_vtable_call.remove(&m.get_displacement());
                    }
                }
                [Operand::Reg { reg: dst, .. }, Operand::Mem(m)]
                    if m.get_base() == Some(RegId::Rsp) && m.get_index().is_none() =>
                {
                    reg_hub_owner.remove(dst);
                    if let Some(vc) = stack_vtable_call.get(&m.get_displacement()).cloned() {
                        reg_vtable_call.insert(*dst, vc);
                    } else {
                        reg_vtable_call.remove(dst);
                    }
                }
                [Operand::Reg { reg: dst, .. }, Operand::Mem(m)]
                    if m.get_base() == Some(heap_reg)
                        && m.get_scale() == 8
                        && m.get_displacement() >= vtable_base
                        && (m.get_displacement() - vtable_base) % 8 == 0
                        && m.get_size_bytes() == 8 =>
                {
                    let slot = ((m.get_displacement() - vtable_base) / 8) as usize;
                    let owner = m
                        .get_index()
                        .and_then(|ir| reg_hub_owner.get(&ir).cloned())
                        .unwrap_or_else(|| "java/lang/Object".to_string());
                    reg_hub_owner.remove(dst);
                    reg_vtable_call.insert(*dst, (owner, slot));
                }
                [Operand::Reg { reg: dst, .. }, Operand::Mem(m)]
                    if m.get_displacement() == 0 && m.get_size_bytes() == 4 =>
                {
                    let obj_reg = if m.get_base() == Some(heap_reg) && m.get_scale() == 8 {
                        m.get_index()
                    } else if m.get_index().is_none() {
                        m.get_base()
                    } else {
                        None
                    };
                    reg_vtable_call.remove(dst);
                    if let Some(JavaType::Object(cls)) = obj_reg.and_then(|r| reg_types.get(&r)) {
                        reg_hub_owner.insert(*dst, cls.clone());
                    } else {
                        reg_hub_owner.remove(dst);
                    }
                }
                [Operand::Reg { reg: dst, .. }, _] => {
                    reg_hub_owner.remove(dst);
                    reg_vtable_call.remove(dst);
                }
                _ => {}
            },
            OpKind::Shr => {
                if let [Operand::Reg { reg: dst, .. }, Operand::Imm(5)] = ops
                    && reg_hub_owner.contains_key(dst)
                {
                    reg_vtable_call.remove(dst);
                    return;
                }
                if let Some(Operand::Reg { reg: dst, .. }) = ops.first() {
                    reg_hub_owner.remove(dst);
                    reg_vtable_call.remove(dst);
                }
            }
            OpKind::Call => {
                for &vr in Self::volatile_regs() {
                    reg_hub_owner.remove(&vr);
                    reg_vtable_call.remove(&vr);
                }
            }
            _ => {
                let (_, wdst) = Self::classify_operand_rw(ins.get_op(), ops);
                if let Some(d) = wdst {
                    reg_hub_owner.remove(&d);
                    reg_vtable_call.remove(&d);
                }
            }
        }
    }

    fn check_ret_live_ins(
        ins: &g2b_arch::DecodedInstruction,
        ret_reg: RegId,
        fp_ret_reg: RegId,
        caller_is_void: bool,
    ) -> Option<Option<u16>> {
        if ins.get_op() == OpKind::Nop {
            return None;
        }
        if ins.get_op() == OpKind::Ret {
            return Some(if caller_is_void { None } else { Some(64) });
        }
        if ins.get_op() == OpKind::Call {
            return Some(None);
        }
        if let Some(zreg) = Self::is_self_zeroing_ins(ins) {
            if zreg == ret_reg || zreg == fp_ret_reg {
                return Some(None);
            }
            return None;
        }
        let ops = ins.get_operands();
        let (reads, write_dst) = Self::classify_operand_rw(ins.get_op(), ops);
        for r in reads {
            match r {
                Operand::Reg { reg, width_bits } if reg == ret_reg || reg == fp_ret_reg => {
                    return Some(Some(width_bits));
                }
                Operand::Mem(m)
                    if (m.get_base() == Some(ret_reg) || m.get_index() == Some(ret_reg)) =>
                {
                    return Some(Some(64));
                }
                _ => {}
            }
        }
        if write_dst == Some(ret_reg) || write_dst == Some(fp_ret_reg) {
            return Some(None);
        }
        None
    }

    fn step_ret_backwards_ins(
        ins: &g2b_arch::DecodedInstruction,
        track_reg: &mut RegId,
        fp_ret_reg: RegId,
        heap_reg: RegId,
        call_ctx: Option<(SignatureContext<'_>, &HashMap<u64, MethodSignature>)>,
    ) -> Option<Option<JavaType>> {
        if ins.get_op() == OpKind::Ret || ins.get_op() == OpKind::Nop {
            return None;
        }
        let ops = ins.get_operands();
        if ins.get_op() == OpKind::Call {
            if let Some((ctx, sigs)) = call_ctx
                && *track_reg == RegId::Rax
                && let Some(Operand::BranchTarget(target)) = ops.first()
            {
                if let Some(csig) = sigs.get(target)
                    && *csig.get_return_type() != JavaType::Void
                {
                    return Some(Some(csig.get_return_type().clone()));
                }
                if let Some(rty) = Self::infer_known_runtime_call_ret(*target, ctx) {
                    return Some(Some(rty));
                }
            }
            return Some(None);
        }
        if let Some(Operand::Reg { reg, width_bits }) = ops.first() {
            if *reg == fp_ret_reg
                && matches!(
                    ins.get_op(),
                    OpKind::MovSs
                        | OpKind::AddSs
                        | OpKind::SubSs
                        | OpKind::MulSs
                        | OpKind::DivSs
                        | OpKind::SqrtSs
                        | OpKind::CvtSi2Ss
                        | OpKind::CvtSd2Ss
                        | OpKind::RoundSs
                        | OpKind::MovSd
                        | OpKind::AddSd
                        | OpKind::SubSd
                        | OpKind::MulSd
                        | OpKind::DivSd
                        | OpKind::SqrtSd
                        | OpKind::CvtSi2Sd
                        | OpKind::CvtSs2Sd
                        | OpKind::RoundSd
                )
            {
                return Some(Some(
                    if matches!(
                        ins.get_op(),
                        OpKind::MovSs
                            | OpKind::AddSs
                            | OpKind::SubSs
                            | OpKind::MulSs
                            | OpKind::DivSs
                            | OpKind::SqrtSs
                            | OpKind::CvtSi2Ss
                            | OpKind::CvtSd2Ss
                            | OpKind::RoundSs
                    ) {
                        JavaType::Float
                    } else {
                        JavaType::Double
                    },
                ));
            }
            if *reg == *track_reg && Self::writes_first_operand(ins.get_op()) {
                if ins.get_op() == OpKind::Mov
                    && let Some(Operand::Reg { reg: src, .. }) = ops.get(1)
                {
                    if *src == heap_reg {
                        return Some(Some(JavaType::Object("java/lang/Object".to_string())));
                    }
                    *track_reg = *src;
                    return None;
                }
                if ins.get_op() == OpKind::Lea
                    && let Some(Operand::Mem(m)) = ops.get(1)
                    && m.get_base() == Some(heap_reg)
                {
                    return Some(Some(JavaType::Object("java/lang/Object".to_string())));
                }
                return Some(Some(if *width_bits <= 32 {
                    JavaType::Int
                } else {
                    JavaType::Long
                }));
            }
        }
        for op in ops {
            if let Operand::Mem(m) = op
                && m.get_base() == Some(heap_reg)
                && m.get_index() == Some(*track_reg)
            {
                return Some(None);
            }
        }
        None
    }

    #[allow(clippy::type_complexity)]
    fn build_vtable_slot_groups(
        meta: &SvmMetadata,
        skeleton: Option<&FieldSkeleton>,
        method_name_by_va: &HashMap<u64, &str>,
        app_factories: &HashMap<u64, (String, String)>,
    ) -> (
        Vec<Vec<u64>>,
        HashMap<u64, usize>,
        HashMap<(String, usize), Vec<usize>>,
        HashMap<usize, Vec<usize>>,
    ) {
        let mut buckets: HashMap<(String, usize, String), Vec<u64>> = HashMap::new();
        let mut owner_slot_vas: HashMap<(String, usize), HashSet<u64>> = HashMap::new();
        let mut va_slots: HashMap<u64, HashSet<usize>> = HashMap::new();
        let mut all_vas: Vec<u64> = Vec::new();
        let mut va_seen: HashSet<u64> = HashSet::new();

        for hub in meta.get_hubs() {
            if hub.is_primitive() || hub.is_array() || hub.get_vtable().is_empty() {
                continue;
            }
            let matching_slots: Vec<(usize, u64, &str)> = hub
                .get_vtable()
                .iter()
                .enumerate()
                .filter_map(|(slot, &va)| {
                    let &mname = method_name_by_va.get(&va)?;
                    if mname == "<init>" || mname == "<clinit>" || app_factories.contains_key(&va) {
                        None
                    } else {
                        Some((slot, va, mname))
                    }
                })
                .collect();
            if matching_slots.is_empty() {
                continue;
            }
            let hub_internal = sanitize_internal_name(hub.get_name());
            let mut ancs: Vec<String> = vec![hub_internal.clone()];
            if let Some(skel) = skeleton {
                for a in skel.get_all_ancestors(&hub_internal) {
                    if a != "java/lang/Object"
                        && a != "java/io/Serializable"
                        && a != "java/lang/Cloneable"
                    {
                        ancs.push(a);
                    }
                }
            }
            for (slot, va, mname) in matching_slots {
                if va_seen.insert(va) {
                    all_vas.push(va);
                }
                va_slots.entry(va).or_default().insert(slot);
                for anc in &ancs {
                    buckets
                        .entry((anc.clone(), slot, mname.to_string()))
                        .or_default()
                        .push(va);
                    owner_slot_vas
                        .entry((anc.clone(), slot))
                        .or_default()
                        .insert(va);
                }
            }
        }

        if all_vas.is_empty() {
            return (Vec::new(), HashMap::new(), HashMap::new(), HashMap::new());
        }

        let va_to_idx: HashMap<u64, usize> =
            all_vas.iter().enumerate().map(|(i, &va)| (va, i)).collect();
        let mut parent: Vec<usize> = (0..all_vas.len()).collect();

        fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }

        for vas in buckets.values() {
            if vas.len() < 2 {
                continue;
            }
            let r0 = uf_find(&mut parent, va_to_idx[&vas[0]]);
            for &va in &vas[1..] {
                let rx = uf_find(&mut parent, va_to_idx[&va]);
                if rx != r0 {
                    parent[rx] = r0;
                }
            }
        }

        let mut root_to_gid: HashMap<usize, usize> = HashMap::new();
        let mut groups: Vec<Vec<u64>> = Vec::new();
        let mut va_to_group: HashMap<u64, usize> = HashMap::new();
        for (i, &va) in all_vas.iter().enumerate() {
            let root = uf_find(&mut parent, i);
            let gid = *root_to_gid.entry(root).or_insert_with(|| {
                let id = groups.len();
                groups.push(Vec::new());
                id
            });
            groups[gid].push(va);
            va_to_group.insert(va, gid);
        }

        let mut owner_slot_to_groups: HashMap<(String, usize), Vec<usize>> = HashMap::new();
        for ((owner, slot), vas) in owner_slot_vas {
            let mut gset: Vec<usize> = Vec::new();
            for va in vas {
                if let Some(&gid) = va_to_group.get(&va)
                    && !gset.contains(&gid)
                {
                    gset.push(gid);
                }
            }
            owner_slot_to_groups.insert((owner, slot), gset);
        }

        let mut slot_to_groups: HashMap<usize, Vec<usize>> = HashMap::new();
        for (va, slots) in va_slots {
            if let Some(&gid) = va_to_group.get(&va) {
                for slot in slots {
                    let entry = slot_to_groups.entry(slot).or_default();
                    if !entry.contains(&gid) {
                        entry.push(gid);
                    }
                }
            }
        }

        (groups, va_to_group, owner_slot_to_groups, slot_to_groups)
    }

    #[allow(clippy::too_many_arguments)]
    fn is_path_provably_void(
        bid: usize,
        blocks: &[crate::MachineBlock],
        preds: &[Vec<usize>],
        ret_reg: RegId,
        fp_ret_reg: RegId,
        ctx: SignatureContext<'_>,
        pinned_sigs: &HashSet<u64>,
        sigs: &HashMap<u64, MethodSignature>,
        depth: usize,
        visited: &mut HashSet<usize>,
    ) -> bool {
        if depth > 4 {
            return false;
        }
        if !visited.insert(bid) {
            return true;
        }
        if blocks[bid].tlab_alloc.is_some() {
            return false;
        }
        for ins in blocks[bid].instructions.iter().rev() {
            let op = ins.get_op();
            if op == OpKind::Ret || op == OpKind::Nop {
                continue;
            }
            if op == OpKind::Call {
                if let Some(Operand::BranchTarget(target)) = ins.get_operands().first() {
                    if pinned_sigs.contains(target)
                        && sigs
                            .get(target)
                            .is_some_and(|s| *s.get_return_type() == JavaType::Void)
                    {
                        return true;
                    }
                    if let Some(callee) = ctx.meta.get_code_info().find_method_at(*target) {
                        let cls = callee.get_class_name();
                        let mname = callee.get_method_name();
                        if mname == "<init>"
                            || (cls == "java.awt.Window"
                                && matches!(mname, "toFront_NoClientCode" | "doDispose"))
                            || (cls == "sun.awt.windows.WWindowPeer" && mname == "_toFront")
                        {
                            return true;
                        }
                        if ctx.jdk.contains_class(cls)
                            && let Some(jsig) =
                                ctx.jdk
                                    .resolve_public_call(cls, mname, &[], &[], None, None, None)
                            && *jsig.get_return_type() == JavaType::Void
                        {
                            return true;
                        }
                    }
                }
                return false;
            }
            if let Some(Operand::Reg { reg, .. }) = ins.get_operands().first()
                && (*reg == ret_reg || *reg == fp_ret_reg)
                && Self::writes_first_operand(op)
            {
                return false;
            }
        }
        if preds[bid].is_empty() {
            return bid == 0;
        }
        preds[bid].iter().all(|&p| {
            Self::is_path_provably_void(
                p,
                blocks,
                preds,
                ret_reg,
                fp_ret_reg,
                ctx,
                pinned_sigs,
                sigs,
                depth + 1,
                visited,
            )
        })
    }

    fn is_provably_void_method(
        cfg: &MachineCfg,
        cur_sig: &MethodSignature,
        abi: &dyn TargetAbi,
        ctx: SignatureContext<'_>,
        pinned_sigs: &HashSet<u64>,
        sigs: &HashMap<u64, MethodSignature>,
    ) -> bool {
        if cur_sig
            .get_params()
            .iter()
            .any(|p| matches!(p, JavaType::Float | JavaType::Double))
        {
            return false;
        }
        let blocks = cfg.get_blocks();
        let ret_blocks: Vec<usize> = blocks
            .iter()
            .filter(|b| {
                b.instructions
                    .last()
                    .is_some_and(|i| i.get_op() == OpKind::Ret)
            })
            .map(|b| b.id)
            .collect();
        if ret_blocks.is_empty() {
            return false;
        }
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); blocks.len()];
        for blk in blocks {
            for &s in &blk.successors {
                preds[s].push(blk.id);
            }
        }
        let ret_reg = abi.get_int_return_register();
        let fp_ret_reg = abi.get_float_return_register();
        ret_blocks.iter().all(|&rb| {
            let mut visited = HashSet::new();
            Self::is_path_provably_void(
                rb,
                blocks,
                &preds,
                ret_reg,
                fp_ret_reg,
                ctx,
                pinned_sigs,
                sigs,
                0,
                &mut visited,
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn unify_vtable_group_signatures(
        groups: &[Vec<u64>],
        pinned_sigs: &HashSet<u64>,
        group_has_caller: &HashSet<usize>,
        group_ret_used: &HashSet<usize>,
        cfgs: &HashMap<u64, MachineCfg>,
        abi: &dyn TargetAbi,
        ctx: SignatureContext<'_>,
        skeleton: Option<&FieldSkeleton>,
        sigs: &mut HashMap<u64, MethodSignature>,
        changed_vas: &mut HashSet<u64>,
    ) -> bool {
        let mut changed = false;
        for (gid, members) in groups.iter().enumerate() {
            if members.len() < 2 {
                continue;
            }
            let pinned_sig = members
                .iter()
                .find(|va| pinned_sigs.contains(va))
                .and_then(|va| sigs.get(va).cloned());

            if let Some(psig) = pinned_sig {
                for &va in members {
                    if pinned_sigs.contains(&va) {
                        continue;
                    }
                    if let Some(cur) = sigs.get(&va)
                        && !cur.is_static()
                        && (cur.get_params() != psig.get_params()
                            || cur.get_return_type() != psig.get_return_type())
                    {
                        sigs.insert(
                            va,
                            MethodSignature::new(
                                psig.get_params().to_vec(),
                                psig.get_return_type().clone(),
                                false,
                            ),
                        );
                        changed_vas.insert(va);
                        changed = true;
                    }
                }
                continue;
            }

            let member_sigs: Vec<(u64, MethodSignature)> = members
                .iter()
                .filter_map(|&va| {
                    let s = sigs.get(&va)?;
                    if s.is_static() {
                        None
                    } else {
                        Some((va, s.clone()))
                    }
                })
                .collect();
            if member_sigs.len() < 2 {
                continue;
            }

            let max_params = member_sigs
                .iter()
                .map(|(_, s)| s.get_params().len())
                .max()
                .unwrap_or(0);
            let mut unified_params: Vec<JavaType> = Vec::with_capacity(max_params);
            for pi in 0..max_params {
                let mut observed: Vec<JavaType> = Vec::new();
                for (_, s) in &member_sigs {
                    if let Some(pty) = s.get_params().get(pi) {
                        observed.push(pty.clone());
                    }
                }
                let ty = Self::unify_type_list(&observed, skeleton).unwrap_or(JavaType::Int);
                unified_params.push(ty);
            }

            let any_provably_void = member_sigs.iter().any(|(va, s)| {
                cfgs.get(va).is_some_and(|cfg| {
                    Self::is_provably_void_method(cfg, s, abi, ctx, pinned_sigs, sigs)
                })
            });
            let unified_ret = if (group_has_caller.contains(&gid) && !group_ret_used.contains(&gid))
                || any_provably_void
            {
                JavaType::Void
            } else {
                let rets: Vec<JavaType> = member_sigs
                    .iter()
                    .map(|(_, s)| s.get_return_type().clone())
                    .collect();
                if rets.iter().all(|r| *r == JavaType::Void) {
                    JavaType::Void
                } else {
                    let non_void: Vec<JavaType> =
                        rets.into_iter().filter(|r| *r != JavaType::Void).collect();
                    Self::unify_type_list(&non_void, skeleton).unwrap_or(JavaType::Void)
                }
            };

            for (va, cur) in &member_sigs {
                if cur.get_params() != unified_params.as_slice()
                    || *cur.get_return_type() != unified_ret
                {
                    sigs.insert(
                        *va,
                        MethodSignature::new(unified_params.clone(), unified_ret.clone(), false),
                    );
                    changed_vas.insert(*va);
                    changed = true;
                }
            }
        }
        changed
    }

    fn unify_type_list(types: &[JavaType], skeleton: Option<&FieldSkeleton>) -> Option<JavaType> {
        let mut refs: Vec<JavaType> = Vec::new();
        let mut prims: Vec<JavaType> = Vec::new();
        for t in types {
            if *t == JavaType::Unknown || *t == JavaType::Void {
                continue;
            }
            if t.is_reference() {
                if *t != JavaType::Null {
                    let pub_t = match skeleton {
                        Some(skel) => skel.to_public_accessible_type(t),
                        None => t.clone(),
                    };
                    refs.push(pub_t);
                }
            } else {
                prims.push(t.clone());
            }
        }
        if !refs.is_empty() {
            let mut acc = refs[0].clone();
            for r in &refs[1..] {
                acc = match skeleton {
                    Some(skel) => skel.lca_type(&acc, r),
                    None => acc.merge(r),
                };
            }
            return Some(acc);
        }
        if !prims.is_empty() {
            if prims.iter().all(|p| *p == prims[0]) {
                return Some(prims[0].clone());
            }
            if prims.contains(&JavaType::Double) {
                return Some(JavaType::Double);
            }
            if prims.contains(&JavaType::Long) {
                return Some(JavaType::Long);
            }
            return Some(JavaType::Int);
        }
        None
    }
}
