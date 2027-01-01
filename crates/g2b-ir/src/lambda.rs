use std::collections::{HashMap, HashSet};

use crate::jir::LocalId;
use crate::{
    InvokeKind, JavaType, JirBlock, JirClass, JirExpr, JirLocal, JirMethod, JirStmt, JirTerminator,
    LambdaDesugarInfo, MethodSignature,
};

pub struct LambdaDesugarPass;

impl LambdaDesugarPass {
    pub fn run(classes: &mut Vec<JirClass>) {
        let mut lambda_specs: HashMap<String, LambdaCandidate> = HashMap::new();
        for cls in classes.iter() {
            let name = cls.get_internal_name();
            if !name.contains("$$Lambda_") {
                continue;
            }
            let Some((host_name, _)) = name.split_once("$$Lambda_") else {
                continue;
            };
            let Some(iface) = cls.get_interfaces().first().cloned() else {
                continue;
            };
            let Some(sam_method) = cls
                .get_methods()
                .iter()
                .find(|m| m.get_name() != "<init>" && m.get_name() != "<clinit>")
                .cloned()
            else {
                continue;
            };
            let mut captured_fields: Vec<(String, JavaType)> = cls
                .get_fields()
                .iter()
                .filter(|f| !f.is_static())
                .map(|f| (f.get_name().to_string(), f.get_java_type().clone()))
                .collect();
            captured_fields.sort_by(|a, b| a.0.cmp(&b.0));

            lambda_specs.insert(
                name.to_string(),
                LambdaCandidate {
                    host_class: host_name.to_string(),
                    interface_name: iface,
                    sam_method,
                    captured_fields,
                },
            );
        }

        if lambda_specs.is_empty() {
            return;
        }

        let mut synth_methods: HashMap<String, Vec<JirMethod>> = HashMap::new();
        let mut synth_counter = 0usize;
        let mut used_concretely: HashSet<String> = HashSet::new();

        for cls in classes.iter() {
            if lambda_specs.contains_key(cls.get_internal_name()) {
                continue;
            }
            for m in cls.get_methods() {
                for blk in m.get_blocks() {
                    for stmt in blk.get_stmts() {
                        Self::collect_concrete_refs_stmt(stmt, &lambda_specs, &mut used_concretely);
                    }
                    Self::collect_concrete_refs_term(
                        blk.get_terminator(),
                        &lambda_specs,
                        &mut used_concretely,
                    );
                }
            }
        }

        for cls in classes.iter_mut() {
            if lambda_specs.contains_key(cls.get_internal_name()) {
                continue;
            }
            let host_name = cls.get_internal_name().to_string();
            for m in cls.get_methods_mut() {
                Self::rewrite_method_lambdas(
                    &host_name,
                    m,
                    &lambda_specs,
                    &mut synth_methods,
                    &mut synth_counter,
                );
            }
        }

        for cls in classes.iter_mut() {
            if let Some(extra) = synth_methods.remove(cls.get_internal_name()) {
                cls.get_methods_mut().extend(extra);
            }
        }

        let mut still_referenced: HashSet<String> = HashSet::new();
        for cls in classes.iter() {
            if lambda_specs.contains_key(cls.get_internal_name()) {
                continue;
            }
            for f in cls.get_fields() {
                if let JavaType::Object(ref o) = *f.get_java_type() {
                    still_referenced.insert(o.clone());
                }
            }
            for m in cls.get_methods() {
                for l in m.get_locals() {
                    if let JavaType::Object(ref o) = *l.get_java_type() {
                        still_referenced.insert(o.clone());
                    }
                }
                for blk in m.get_blocks() {
                    for stmt in blk.get_stmts() {
                        Self::collect_all_class_refs_stmt(stmt, &mut still_referenced);
                    }
                    Self::collect_all_class_refs_term(blk.get_terminator(), &mut still_referenced);
                }
            }
        }

        classes.retain(|cls| {
            let name = cls.get_internal_name();
            if !lambda_specs.contains_key(name) {
                return true;
            }
            used_concretely.contains(name) || still_referenced.contains(name)
        });
    }

    fn rewrite_method_lambdas(
        host_class: &str,
        method: &mut JirMethod,
        specs: &HashMap<String, LambdaCandidate>,
        synth_methods: &mut HashMap<String, Vec<JirMethod>>,
        synth_counter: &mut usize,
    ) {
        let mut alloc_locals: HashMap<LocalId, String> = HashMap::new();
        for blk in method.get_blocks() {
            for stmt in blk.get_stmts() {
                if let JirStmt::Assign {
                    dst,
                    expr: JirExpr::NewObject(cls),
                } = stmt
                    && specs.contains_key(cls)
                {
                    alloc_locals.insert(*dst, cls.clone());
                }
            }
        }

        if alloc_locals.is_empty() {
            return;
        }

        let mut desugarable: HashMap<LocalId, (String, HashMap<String, JirExpr>)> = HashMap::new();
        for (loc_id, lam_cls) in &alloc_locals {
            let mut captures: HashMap<String, JirExpr> = HashMap::new();
            let mut safe = true;
            for blk in method.get_blocks() {
                for stmt in blk.get_stmts() {
                    match stmt {
                        JirStmt::StoreField {
                            object: JirExpr::Local(oid, _),
                            owner,
                            name,
                            value,
                            ..
                        } if oid == loc_id && owner == lam_cls => {
                            captures.insert(name.clone(), value.clone());
                        }
                        JirStmt::Invoke {
                            owner, name, args, ..
                        } => {
                            if let Some(JirExpr::Local(aid, _)) = args.first() {
                                if aid == loc_id {
                                    let cand = &specs[lam_cls];
                                    if owner != lam_cls || name != cand.sam_method.get_name() {
                                        safe = false;
                                    }
                                }
                            } else if args
                                .iter()
                                .any(|a| matches!(a, JirExpr::Local(aid, _) if aid == loc_id))
                            {
                                safe = false;
                            }
                        }
                        JirStmt::Assign {
                            expr: JirExpr::Local(sid, _),
                            ..
                        } if sid == loc_id => {
                            safe = false;
                        }
                        _ => {}
                    }
                }
            }
            if safe {
                desugarable.insert(*loc_id, (lam_cls.clone(), captures));
            }
        }

        if desugarable.is_empty() {
            return;
        }

        let mut indy_for_local: HashMap<
            LocalId,
            (LambdaDesugarInfo, Vec<JirExpr>, String, String),
        > = HashMap::new();
        for (loc_id, (lam_cls, captures)) in &desugarable {
            let cand = &specs[lam_cls];
            let impl_name = format!("lambda$g2b_{}", *synth_counter);
            *synth_counter += 1;

            let mut used_fields: Vec<(String, JavaType, JirExpr)> = Vec::new();
            for (fname, fty) in &cand.captured_fields {
                if let Some(val) = captures.get(fname) {
                    used_fields.push((fname.clone(), fty.clone(), val.clone()));
                }
            }

            let synth = Self::synthesize_static_lambda_target(
                &impl_name,
                &cand.sam_method,
                lam_cls,
                &used_fields,
            );
            let impl_desc = synth.get_signature().get_descriptor();
            synth_methods
                .entry(cand.host_class.clone())
                .or_default()
                .push(synth);

            let cap_types: Vec<JavaType> = used_fields.iter().map(|(_, t, _)| t.clone()).collect();
            let cap_args: Vec<JirExpr> = used_fields.iter().map(|(_, _, e)| e.clone()).collect();
            let info = LambdaDesugarInfo::new(
                cand.interface_name.clone(),
                cand.sam_method.get_name().to_string(),
                cand.sam_method.get_signature().get_descriptor(),
                host_class.to_string(),
                impl_name,
                impl_desc,
                true,
                cap_types,
            );
            indy_for_local.insert(
                *loc_id,
                (
                    info,
                    cap_args,
                    cand.interface_name.clone(),
                    cand.sam_method.get_name().to_string(),
                ),
            );
        }

        for loc in method.get_locals_mut() {
            if let Some((_, _, iface, _)) = indy_for_local.get(&loc.get_id()) {
                *loc = JirLocal::new(
                    loc.get_id(),
                    loc.get_name().to_string(),
                    JavaType::Object(iface.clone()),
                    loc.is_param(),
                );
            }
        }

        let mut emitted_indy: HashSet<LocalId> = HashSet::new();
        for blk in method.get_blocks_mut() {
            let old_stmts = std::mem::take(blk.get_stmts_mut());
            let mut new_stmts = Vec::with_capacity(old_stmts.len());
            for stmt in old_stmts {
                match stmt {
                    JirStmt::Assign {
                        dst,
                        expr: JirExpr::NewObject(_),
                    } if indy_for_local.contains_key(&dst) => {
                        continue;
                    }
                    JirStmt::StoreField {
                        object: JirExpr::Local(oid, _),
                        ..
                    } if indy_for_local.contains_key(&oid) => {
                        continue;
                    }
                    JirStmt::Invoke {
                        dst,
                        name,
                        desc,
                        mut args,
                        return_type,
                        ..
                    } if args.first().is_some_and(
                        |a| matches!(a, JirExpr::Local(aid, _) if indy_for_local.contains_key(aid)),
                    ) =>
                    {
                        let JirExpr::Local(aid, _) = args[0] else {
                            unreachable!();
                        };
                        let (info, cap_args, iface, sam_name) = &indy_for_local[&aid];
                        if emitted_indy.insert(aid) {
                            new_stmts.push(JirStmt::Assign {
                                dst: aid,
                                expr: JirExpr::InvokeDynamicLambda {
                                    info: info.clone(),
                                    captured_args: cap_args.clone(),
                                },
                            });
                        }
                        args[0] = JirExpr::Local(aid, JavaType::Object(iface.clone()));
                        new_stmts.push(JirStmt::Invoke {
                            dst,
                            kind: InvokeKind::Interface,
                            owner: iface.clone(),
                            name: if name == *sam_name {
                                sam_name.clone()
                            } else {
                                name
                            },
                            desc,
                            args,
                            return_type,
                        });
                    }
                    other => new_stmts.push(other),
                }
            }
            *blk.get_stmts_mut() = new_stmts;
        }
    }

    fn synthesize_static_lambda_target(
        impl_name: &str,
        sam_method: &JirMethod,
        lambda_cls: &str,
        captured: &[(String, JavaType, JirExpr)],
    ) -> JirMethod {
        let mut params = Vec::new();
        for (_, ty, _) in captured {
            params.push(ty.clone());
        }
        params.extend(sam_method.get_signature().get_params().iter().cloned());
        let sig = MethodSignature::new(
            params,
            sam_method.get_signature().get_return_type().clone(),
            true,
        );

        let mut new_locals = Vec::new();
        let mut cap_field_to_local: HashMap<String, (LocalId, JavaType)> = HashMap::new();
        for (i, (fname, ty, _)) in captured.iter().enumerate() {
            let id = LocalId(new_locals.len() as u32);
            new_locals.push(JirLocal::new(id, format!("cap{i}"), ty.clone(), true));
            cap_field_to_local.insert(fname.clone(), (id, ty.clone()));
        }

        let mut old_to_new: HashMap<LocalId, LocalId> = HashMap::new();
        let mut this_old_id = None;
        for loc in sam_method.get_locals() {
            if loc.is_param() && loc.get_name() == "this" {
                this_old_id = Some(loc.get_id());
                continue;
            }
            let new_id = LocalId(new_locals.len() as u32);
            old_to_new.insert(loc.get_id(), new_id);
            new_locals.push(JirLocal::new(
                new_id,
                loc.get_name().to_string(),
                loc.get_java_type().clone(),
                loc.is_param(),
            ));
        }

        let new_blocks: Vec<JirBlock> = sam_method
            .get_blocks()
            .iter()
            .map(|blk| {
                let stmts: Vec<JirStmt> = blk
                    .get_stmts()
                    .iter()
                    .map(|s| {
                        Self::remap_stmt(
                            s,
                            this_old_id,
                            lambda_cls,
                            &cap_field_to_local,
                            &old_to_new,
                        )
                    })
                    .collect();
                let term = Self::remap_term(
                    blk.get_terminator(),
                    this_old_id,
                    lambda_cls,
                    &cap_field_to_local,
                    &old_to_new,
                );
                JirBlock::new(blk.get_id(), blk.get_source_va(), stmts, term).with_exception_catch(
                    blk.get_exception_catch_local()
                        .map(|id| old_to_new.get(&id).copied().unwrap_or(id)),
                )
            })
            .collect();

        JirMethod::new(
            impl_name.to_string(),
            sig,
            0x100a,
            sam_method.get_source_va(),
            new_locals,
            new_blocks,
            sam_method.get_exception_handlers().to_vec(),
            sam_method.needs_jdk_bridge(),
        )
    }

    fn remap_expr(
        expr: &JirExpr,
        this_id: Option<LocalId>,
        lambda_cls: &str,
        cap_map: &HashMap<String, (LocalId, JavaType)>,
        local_map: &HashMap<LocalId, LocalId>,
    ) -> JirExpr {
        match expr {
            JirExpr::LoadField {
                object,
                owner,
                name,
                desc,
                java_type,
            } => {
                if owner == lambda_cls
                    && matches!(object.as_ref(), JirExpr::Local(oid, _) if Some(*oid) == this_id)
                {
                    if let Some((cid, cty)) = cap_map.get(name) {
                        return JirExpr::Local(*cid, cty.clone());
                    }
                    return JirExpr::ConstInt(0);
                }
                JirExpr::LoadField {
                    object: Box::new(Self::remap_expr(
                        object, this_id, lambda_cls, cap_map, local_map,
                    )),
                    owner: owner.clone(),
                    name: name.clone(),
                    desc: desc.clone(),
                    java_type: java_type.clone(),
                }
            }
            JirExpr::Local(id, ty) => {
                if Some(*id) == this_id {
                    return JirExpr::ConstNull;
                }
                let mapped = local_map.get(id).copied().unwrap_or(*id);
                JirExpr::Local(mapped, ty.clone())
            }
            JirExpr::ArrayLength(arr) => JirExpr::ArrayLength(Box::new(Self::remap_expr(
                arr, this_id, lambda_cls, cap_map, local_map,
            ))),
            JirExpr::LoadArray {
                array,
                index,
                elem_type,
            } => JirExpr::LoadArray {
                array: Box::new(Self::remap_expr(
                    array, this_id, lambda_cls, cap_map, local_map,
                )),
                index: Box::new(Self::remap_expr(
                    index, this_id, lambda_cls, cap_map, local_map,
                )),
                elem_type: elem_type.clone(),
            },
            JirExpr::LoadUtf16CharLE {
                byte_array,
                byte_index,
            } => JirExpr::LoadUtf16CharLE {
                byte_array: Box::new(Self::remap_expr(
                    byte_array, this_id, lambda_cls, cap_map, local_map,
                )),
                byte_index: Box::new(Self::remap_expr(
                    byte_index, this_id, lambda_cls, cap_map, local_map,
                )),
            },
            JirExpr::StringUtf16Bytes(s) => JirExpr::StringUtf16Bytes(Box::new(Self::remap_expr(
                s, this_id, lambda_cls, cap_map, local_map,
            ))),
            JirExpr::NewArray { elem_type, length } => JirExpr::NewArray {
                elem_type: elem_type.clone(),
                length: Box::new(Self::remap_expr(
                    length, this_id, lambda_cls, cap_map, local_map,
                )),
            },
            JirExpr::InstanceOf { expr, class_name } => JirExpr::InstanceOf {
                expr: Box::new(Self::remap_expr(
                    expr, this_id, lambda_cls, cap_map, local_map,
                )),
                class_name: class_name.clone(),
            },
            JirExpr::CheckCast {
                expr,
                class_name,
                java_type,
            } => JirExpr::CheckCast {
                expr: Box::new(Self::remap_expr(
                    expr, this_id, lambda_cls, cap_map, local_map,
                )),
                class_name: class_name.clone(),
                java_type: java_type.clone(),
            },
            JirExpr::Unary {
                op,
                operand,
                java_type,
            } => JirExpr::Unary {
                op: *op,
                operand: Box::new(Self::remap_expr(
                    operand, this_id, lambda_cls, cap_map, local_map,
                )),
                java_type: java_type.clone(),
            },
            JirExpr::Binary {
                op,
                lhs,
                rhs,
                java_type,
            } => JirExpr::Binary {
                op: *op,
                lhs: Box::new(Self::remap_expr(
                    lhs, this_id, lambda_cls, cap_map, local_map,
                )),
                rhs: Box::new(Self::remap_expr(
                    rhs, this_id, lambda_cls, cap_map, local_map,
                )),
                java_type: java_type.clone(),
            },
            JirExpr::Select {
                lhs,
                rhs,
                cmp,
                true_val,
                false_val,
                java_type,
            } => JirExpr::Select {
                lhs: Box::new(Self::remap_expr(
                    lhs, this_id, lambda_cls, cap_map, local_map,
                )),
                rhs: Box::new(Self::remap_expr(
                    rhs, this_id, lambda_cls, cap_map, local_map,
                )),
                cmp: *cmp,
                true_val: Box::new(Self::remap_expr(
                    true_val, this_id, lambda_cls, cap_map, local_map,
                )),
                false_val: Box::new(Self::remap_expr(
                    false_val, this_id, lambda_cls, cap_map, local_map,
                )),
                java_type: java_type.clone(),
            },
            JirExpr::InvokeDynamicLambda {
                info,
                captured_args,
            } => JirExpr::InvokeDynamicLambda {
                info: info.clone(),
                captured_args: captured_args
                    .iter()
                    .map(|a| Self::remap_expr(a, this_id, lambda_cls, cap_map, local_map))
                    .collect(),
            },
            other => other.clone(),
        }
    }

    fn remap_stmt(
        stmt: &JirStmt,
        this_id: Option<LocalId>,
        lambda_cls: &str,
        cap_map: &HashMap<String, (LocalId, JavaType)>,
        local_map: &HashMap<LocalId, LocalId>,
    ) -> JirStmt {
        match stmt {
            JirStmt::Assign { dst, expr } => JirStmt::Assign {
                dst: local_map.get(dst).copied().unwrap_or(*dst),
                expr: Self::remap_expr(expr, this_id, lambda_cls, cap_map, local_map),
            },
            JirStmt::StoreStatic {
                owner,
                name,
                desc,
                value,
            } => JirStmt::StoreStatic {
                owner: owner.clone(),
                name: name.clone(),
                desc: desc.clone(),
                value: Self::remap_expr(value, this_id, lambda_cls, cap_map, local_map),
            },
            JirStmt::StoreField {
                object,
                owner,
                name,
                desc,
                value,
            } => JirStmt::StoreField {
                object: Self::remap_expr(object, this_id, lambda_cls, cap_map, local_map),
                owner: owner.clone(),
                name: name.clone(),
                desc: desc.clone(),
                value: Self::remap_expr(value, this_id, lambda_cls, cap_map, local_map),
            },
            JirStmt::StoreArray {
                array,
                index,
                elem_type,
                value,
            } => JirStmt::StoreArray {
                array: Self::remap_expr(array, this_id, lambda_cls, cap_map, local_map),
                index: Self::remap_expr(index, this_id, lambda_cls, cap_map, local_map),
                elem_type: elem_type.clone(),
                value: Self::remap_expr(value, this_id, lambda_cls, cap_map, local_map),
            },
            JirStmt::Invoke {
                dst,
                kind,
                owner,
                name,
                desc,
                args,
                return_type,
            } => JirStmt::Invoke {
                dst: dst.map(|d| local_map.get(&d).copied().unwrap_or(d)),
                kind: *kind,
                owner: owner.clone(),
                name: name.clone(),
                desc: desc.clone(),
                args: args
                    .iter()
                    .map(|a| Self::remap_expr(a, this_id, lambda_cls, cap_map, local_map))
                    .collect(),
                return_type: return_type.clone(),
            },
            JirStmt::StringConcat { dst, recipe, args } => JirStmt::StringConcat {
                dst: local_map.get(dst).copied().unwrap_or(*dst),
                recipe: recipe.clone(),
                args: args
                    .iter()
                    .map(|a| Self::remap_expr(a, this_id, lambda_cls, cap_map, local_map))
                    .collect(),
            },
            JirStmt::NewInstance {
                dst,
                class_name,
                desc,
                args,
            } => JirStmt::NewInstance {
                dst: dst.map(|d| local_map.get(&d).copied().unwrap_or(d)),
                class_name: class_name.clone(),
                desc: desc.clone(),
                args: args
                    .iter()
                    .map(|a| Self::remap_expr(a, this_id, lambda_cls, cap_map, local_map))
                    .collect(),
            },
            other => other.clone(),
        }
    }

    fn remap_term(
        term: &JirTerminator,
        this_id: Option<LocalId>,
        lambda_cls: &str,
        cap_map: &HashMap<String, (LocalId, JavaType)>,
        local_map: &HashMap<LocalId, LocalId>,
    ) -> JirTerminator {
        match term {
            JirTerminator::Return(Some(e)) => JirTerminator::Return(Some(Self::remap_expr(
                e, this_id, lambda_cls, cap_map, local_map,
            ))),
            JirTerminator::Rethrow(e) => {
                JirTerminator::Rethrow(Self::remap_expr(e, this_id, lambda_cls, cap_map, local_map))
            }
            JirTerminator::CondBranch {
                lhs,
                rhs,
                cmp,
                true_target,
                false_target,
            } => JirTerminator::CondBranch {
                lhs: Self::remap_expr(lhs, this_id, lambda_cls, cap_map, local_map),
                rhs: Self::remap_expr(rhs, this_id, lambda_cls, cap_map, local_map),
                cmp: *cmp,
                true_target: *true_target,
                false_target: *false_target,
            },
            JirTerminator::TableSwitch {
                index,
                low,
                high,
                targets,
                default_target,
            } => JirTerminator::TableSwitch {
                index: Self::remap_expr(index, this_id, lambda_cls, cap_map, local_map),
                low: *low,
                high: *high,
                targets: targets.clone(),
                default_target: *default_target,
            },
            JirTerminator::LookupSwitch {
                key,
                cases,
                default_target,
            } => JirTerminator::LookupSwitch {
                key: Self::remap_expr(key, this_id, lambda_cls, cap_map, local_map),
                cases: cases.clone(),
                default_target: *default_target,
            },
            other => other.clone(),
        }
    }

    fn collect_concrete_refs_expr(
        expr: &JirExpr,
        specs: &HashMap<String, LambdaCandidate>,
        used: &mut HashSet<String>,
    ) {
        match expr {
            JirExpr::InstanceOf { expr, class_name } => {
                if specs.contains_key(class_name) {
                    used.insert(class_name.clone());
                }
                Self::collect_concrete_refs_expr(expr, specs, used);
            }
            JirExpr::CheckCast {
                expr, class_name, ..
            } => {
                if specs.contains_key(class_name) {
                    used.insert(class_name.clone());
                }
                Self::collect_concrete_refs_expr(expr, specs, used);
            }
            JirExpr::LoadStatic { java_type, .. } => {
                if let JavaType::Object(ref cls) = *java_type
                    && specs.contains_key(cls)
                {
                    used.insert(cls.clone());
                }
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::collect_concrete_refs_expr(lhs, specs, used);
                Self::collect_concrete_refs_expr(rhs, specs, used);
            }
            JirExpr::Unary { operand, .. } => {
                Self::collect_concrete_refs_expr(operand, specs, used);
            }
            _ => {}
        }
    }

    fn collect_concrete_refs_stmt(
        stmt: &JirStmt,
        specs: &HashMap<String, LambdaCandidate>,
        used: &mut HashSet<String>,
    ) {
        match stmt {
            JirStmt::Assign { expr, .. } => Self::collect_concrete_refs_expr(expr, specs, used),
            JirStmt::Invoke { args, .. } | JirStmt::StringConcat { args, .. } => {
                for a in args {
                    Self::collect_concrete_refs_expr(a, specs, used);
                }
            }
            JirStmt::NewInstance {
                class_name, args, ..
            } => {
                if specs.contains_key(class_name) {
                    used.insert(class_name.clone());
                }
                for a in args {
                    Self::collect_concrete_refs_expr(a, specs, used);
                }
            }
            _ => {}
        }
    }

    fn collect_concrete_refs_term(
        term: &JirTerminator,
        specs: &HashMap<String, LambdaCandidate>,
        used: &mut HashSet<String>,
    ) {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::collect_concrete_refs_expr(lhs, specs, used);
                Self::collect_concrete_refs_expr(rhs, specs, used);
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::collect_concrete_refs_expr(e, specs, used);
            }
            _ => {}
        }
    }

    fn collect_all_class_refs_expr(expr: &JirExpr, refs: &mut HashSet<String>) {
        match expr {
            JirExpr::NewObject(c)
            | JirExpr::ConstClass(c)
            | JirExpr::InstanceOf { class_name: c, .. }
            | JirExpr::CheckCast { class_name: c, .. } => {
                refs.insert(c.clone());
            }
            JirExpr::LoadStatic { owner, .. } | JirExpr::LoadField { owner, .. } => {
                refs.insert(owner.clone());
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::collect_all_class_refs_expr(lhs, refs);
                Self::collect_all_class_refs_expr(rhs, refs);
            }
            JirExpr::Unary { operand, .. } => Self::collect_all_class_refs_expr(operand, refs),
            _ => {}
        }
    }

    fn collect_all_class_refs_stmt(stmt: &JirStmt, refs: &mut HashSet<String>) {
        match stmt {
            JirStmt::Assign { expr, .. } => Self::collect_all_class_refs_expr(expr, refs),
            JirStmt::StoreField { owner, value, .. }
            | JirStmt::StoreStatic { owner, value, .. } => {
                refs.insert(owner.clone());
                Self::collect_all_class_refs_expr(value, refs);
            }
            JirStmt::Invoke { owner, args, .. } => {
                refs.insert(owner.clone());
                for a in args {
                    Self::collect_all_class_refs_expr(a, refs);
                }
            }
            JirStmt::StringConcat { args, .. } => {
                for a in args {
                    Self::collect_all_class_refs_expr(a, refs);
                }
            }
            JirStmt::NewInstance {
                class_name, args, ..
            } => {
                refs.insert(class_name.clone());
                for a in args {
                    Self::collect_all_class_refs_expr(a, refs);
                }
            }
            _ => {}
        }
    }

    fn collect_all_class_refs_term(term: &JirTerminator, refs: &mut HashSet<String>) {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::collect_all_class_refs_expr(lhs, refs);
                Self::collect_all_class_refs_expr(rhs, refs);
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::collect_all_class_refs_expr(e, refs);
            }
            _ => {}
        }
    }
}

struct LambdaCandidate {
    host_class: String,
    interface_name: String,
    sam_method: JirMethod,
    captured_fields: Vec<(String, JavaType)>,
}
