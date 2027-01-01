//! Recover a Java construction operation from an inlined SVM allocation.
use super::JirOptimizePass;
use std::collections::{BTreeMap, HashMap, HashSet};
mod edits;
mod flow;
mod matcher;
mod packed;
use crate::LiftDiagnostic;
use crate::jir::LocalId;
use crate::{
    CfgSimplifyPass, FieldSkeleton, JavaType, JdkMethodSig, JdkSymbols, JirBlock, JirClass,
    JirExpr, JirLocal, JirMethod, JirStmt, MachineCfg, MethodSignature, StackifyPass,
};
use g2b_binary::BinaryImage;

type Location = (usize, usize);

struct Site {
    pos: Location,
    dst: LocalId,
    owner: String,
    concrete: String,
}

struct Evidence {
    value: JirExpr,
    field: Option<usize>,
    available: usize,
}

struct Choice<'a> {
    sig: &'a JdkMethodSig,
    inputs: Vec<usize>,
    score: matcher::Rank,
}

pub(crate) struct NativeAllocations<'a> {
    pub cfgs: &'a HashMap<u64, MachineCfg>,
    pub image: &'a dyn BinaryImage,
    pub meta: &'a g2b_svm::SvmMetadata,
}

struct Recovery<'a> {
    jdk: &'a JdkSymbols,
    types: &'a FieldSkeleton,
    factories: HashMap<String, Vec<JdkMethodSig>>,
    supers: HashMap<String, Vec<&'a JdkMethodSig>>,
    subclasses: BTreeMap<String, String>,
    native: Option<NativeAllocations<'a>>,
}

impl JirOptimizePass {
    pub(crate) fn recover_allocations(
        classes: &mut Vec<JirClass>,
        jdk: &JdkSymbols,
        types: &FieldSkeleton,
        native: Option<NativeAllocations<'_>>,
    ) -> Vec<LiftDiagnostic> {
        let mut diagnostics = Vec::new();
        // An application subclass cannot use its implicit super() if an
        // ancestor was itself given only argument-taking constructors. Visit
        // all descendants independent of their order in the input.
        let mut supers = HashMap::new();
        let mut children = HashMap::<String, Vec<String>>::new();
        let mut pending = Vec::new();
        for class in classes
            .iter()
            .filter(|c| c.get_access_flags() & 0x0200 == 0)
        {
            let name = class.get_internal_name();
            let parent = class.get_super_name();
            children
                .entry(parent.to_owned())
                .or_default()
                .push(name.to_owned());
            if let Some(ctors) = jdk.super_constructors(parent)
                && !ctors.is_empty()
                && !ctors.iter().any(|c| c.get_params().is_empty())
            {
                supers.insert(name.to_owned(), ctors);
                pending.push(name.to_owned());
            }
        }
        while let Some(parent) = pending.pop() {
            for child in children.get(&parent).into_iter().flatten() {
                if !supers.contains_key(child) {
                    supers.insert(child.clone(), supers[&parent].clone());
                    pending.push(child.clone());
                }
            }
        }
        let mut subclasses = BTreeMap::new();
        let mut targets = HashSet::new();
        let occupied: HashSet<_> = classes
            .iter()
            .map(|c| c.get_internal_name().to_owned())
            .collect();
        let mut jobs = Vec::new();
        for class in classes.iter_mut() {
            let caller = class.get_internal_name().to_owned();
            for m in class.get_methods_mut() {
                let mut sites = Vec::new();
                for (bi, b) in m.get_blocks_mut().iter_mut().enumerate() {
                    for (i, s) in b.get_stmts_mut().iter_mut().enumerate() {
                        let JirStmt::Assign {
                            dst,
                            expr: JirExpr::NewObject(owner),
                        } = s
                        else {
                            continue;
                        };
                        if !supers.contains_key(owner)
                            && (!jdk.needs_constructor(owner) || jdk.boxes_primitive(owner))
                        {
                            continue;
                        }
                        let concrete = owner.clone();
                        *owner = JavaType::from_hub_name(&concrete).get_internal_name();
                        if jdk.requires_subclass(&concrete) {
                            let mut name = format!("__g2b_rt/ctor/{concrete}");
                            while occupied.contains(&name) {
                                name.push('_');
                            }
                            subclasses.insert(concrete.clone(), name);
                            supers.insert(
                                concrete.clone(),
                                jdk.super_constructors(&concrete).unwrap(),
                            );
                        } else if !supers.contains_key(owner) {
                            targets.insert(concrete.clone());
                        }
                        sites.push(Site {
                            pos: (bi, i),
                            dst: *dst,
                            owner: owner.clone(),
                            concrete,
                        });
                    }
                }
                if !sites.is_empty() {
                    jobs.push((format!("{caller}.{}", m.get_name()), m, sites));
                }
            }
        }
        let ctx = Recovery {
            jdk,
            types,
            factories: jdk.allocation_factories(&targets),
            supers,
            subclasses,
            native,
        };
        let mut used: HashMap<String, BTreeMap<String, MethodSignature>> = HashMap::new();
        for (caller, method, sites) in jobs {
            ctx.recover_method(&caller, method, &sites, &mut used, &mut diagnostics);
        }
        for class in classes.iter_mut() {
            if let Some(ctors) = ctx.supers.get(class.get_internal_name()) {
                let sigs = used
                    .remove(class.get_internal_name())
                    // A descendant may need an overload not called directly
                    // by any allocation of the intermediate class.
                    .filter(|_| !children.contains_key(class.get_internal_name()))
                    .map(|set| set.into_values().collect())
                    .unwrap_or_else(|| {
                        ctors
                            .iter()
                            .map(|s| {
                                MethodSignature::new(s.get_params().to_vec(), JavaType::Void, false)
                            })
                            .collect()
                    });
                class.set_super_constructors(sigs);
            }
        }
        for (parent, name) in ctx.subclasses {
            if let Some(ctors) = used.remove(&parent) {
                let mut class = JirClass::new(name, parent, vec![], None, 0x1031, vec![], vec![]);
                class.set_super_constructors(ctors.into_values().collect());
                classes.push(class);
            }
        }
        diagnostics
    }
}

impl Recovery<'_> {
    fn recover_method(
        &self,
        caller: &str,
        method: &mut JirMethod,
        sites: &[Site],
        used: &mut HashMap<String, BTreeMap<String, MethodSignature>>,
        diagnostics: &mut Vec<LiftDiagnostic>,
    ) {
        flow::retain_results(method, sites, self.jdk);
        let flow = flow::Flow::new(method);
        let blocks = method.get_blocks();
        let mut edits = edits::Edits::new(method);
        for site in sites {
            let (bi, i) = site.pos;
            let dst = site.dst;
            let b = &blocks[bi];
            // Some machine-level proxies have already been materialized as
            // a public factory by the lifter. Keep that exact invocation.
            if let Some(factories) = self.factories.get(&site.concrete)
                && let Some(JirStmt::Invoke {
                    dst: Some(to),
                    owner,
                    name,
                    desc,
                    args,
                    ..
                }) = b.get_stmts()[i + 1..].iter().find(|s| {
                    s.defined_local() == Some(dst) || JirOptimizePass::stmt_uses_local(s, dst)
                })
                && *to == dst
                && !args
                    .iter()
                    .any(|e| JirOptimizePass::expr_uses_local(e, dst))
                && factories.iter().any(|f| {
                    f.get_owner() == owner && f.get_name() == name && f.get_descriptor() == desc
                })
            {
                edits.remove_placeholder(site);
                continue;
            }
            if let Some((call, stmt)) = flow.deferred_constructor(site)
                && let JirStmt::NewInstance { desc, .. } = &stmt
                && self.jdk.has_constructor_descriptor(&site.owner, desc)
            {
                edits.pair(site.pos, call, stmt);
                continue;
            }
            let mut captures = Vec::new();
            let mut fields = Vec::new();
            let mut aliases = HashSet::from([dst]);
            let limit = self
                .supers
                .get(&site.owner)
                .and_then(|_| self.types.get_nearest_jdk_super_boundary(&site.owner))
                .map(|(_, n)| n);
            for (j, stmt) in b.get_stmts().iter().enumerate().skip(i + 1) {
                if let Some(defined) = stmt.defined_local() {
                    if defined == dst {
                        break;
                    }
                    aliases.remove(&defined);
                }
                if let JirStmt::Assign {
                    dst: to,
                    expr: JirExpr::Local(from, _),
                } = stmt
                    && aliases.contains(from)
                {
                    aliases.insert(*to);
                    continue;
                }
                if let JirStmt::StoreField {
                    object: JirExpr::Local(local, _),
                    name,
                    value,
                    ..
                } = stmt
                    && aliases.contains(local)
                    && let Some(off) = name
                        .strip_prefix("f_0x")
                        .and_then(|s| usize::from_str_radix(s, 16).ok())
                    && limit.is_none_or(|size| off < size)
                {
                    if !matches!(value,JirExpr::Local(id,_) if aliases.contains(id)) {
                        if aliases
                            .iter()
                            .any(|id| JirOptimizePass::expr_uses_local(value, *id))
                        {
                            break;
                        }
                        let available = if StackifyPass::is_droppable_expr(value) {
                            b.get_stmts()[i + 1..j]
                                .iter()
                                .rposition(|s| {
                                    s.defined_local().is_some_and(|id| {
                                        JirOptimizePass::expr_uses_local(value, id)
                                    })
                                })
                                .map_or(i, |pos| i + 1 + pos)
                        } else {
                            j
                        };
                        captures.push(Evidence {
                            value: value.clone(),
                            field: Some(off),
                            available,
                        });
                    }
                    fields.push(j);
                } else if aliases
                    .iter()
                    .any(|id| JirOptimizePass::stmt_uses_local(stmt, *id))
                    && !matches!(stmt,JirStmt::StoreField{name,value:JirExpr::Local(id,_),..}
                            if aliases.contains(id) && name.starts_with("f_0x"))
                {
                    // The first observable use ends the initialization region.
                    break;
                }
            }
            self.expand_inputs(b, site, &mut captures);
            if let Some(native) = &self.native
                && let Some(cfg) = native.cfgs.get(&method.get_source_va())
                && self
                    .jdk
                    .allocation_constructors(&site.concrete)
                    .iter()
                    .any(|sig| sig.get_params().iter().any(JavaType::is_int_like))
            {
                packed::packed_fields(site, b, cfg, native.image, self.types, &mut captures);
            }
            // Ignore padding, monitor words and compressed pointers when
            // choosing scalar arguments. Fused objects have their own layout.
            let size = self.types.get_min_concrete_instance_size(&site.owner);
            captures.retain(|e| {
                let Some(off) = e.field else {
                    return true;
                };
                if e.value.get_type().is_reference() {
                    return true;
                }
                size.is_none_or(|n| off < n)
                    && !self.types.is_monitor_offset(&site.owner, off)
                    && self.types.is_known_reference_offset(&site.owner, off) != Some(true)
            });
            captures.sort_by_key(|e| e.field);
            flow.add_values(site, &mut captures);
            let ctors = self.supers.get(&site.owner);
            let candidates = self
                .jdk
                .allocation_constructors(&site.concrete)
                .iter()
                .chain(ctors.into_iter().flatten().copied())
                .chain(self.factories.get(&site.concrete).into_iter().flatten());
            let best = candidates
                .filter_map(|sig| self.match_call(sig, &captures))
                .max_by(|a, b| a.score.cmp(&b.score));
            let Some(choice) = best else {
                diagnostics.push(LiftDiagnostic::new(
                    caller.to_owned(),
                    b.get_source_va(),
                    "warning".into(),
                    format!(
                        "could not recover constructor arguments for {} using Java {} signatures",
                        site.concrete,
                        self.jdk.release()
                    ),
                ));
                continue;
            };
            let sig = choice.sig;
            let args: Vec<_> = choice
                .inputs
                .iter()
                .map(|&idx| captures[idx].value.clone())
                .collect();
            let insert = choice
                .inputs
                .iter()
                .map(|&idx| captures[idx].available)
                .max()
                .unwrap_or(i);
            let stmt = if sig.get_name() == "<init>" {
                if ctors.is_some() {
                    used.entry(site.owner.clone()).or_default().insert(
                        sig.get_descriptor().into(),
                        MethodSignature::new(sig.get_params().to_vec(), JavaType::Void, false),
                    );
                }
                JirStmt::NewInstance {
                    dst: Some(dst),
                    class_name: self
                        .subclasses
                        .get(&site.owner)
                        .unwrap_or(&site.owner)
                        .clone(),
                    desc: sig.get_descriptor().into(),
                    args,
                }
            } else {
                let ty = sig.get_return_type().clone();
                if !self.jdk.is_public_class(&site.owner) {
                    edits.set_type(dst, ty.clone());
                }
                JirStmt::Invoke {
                    dst: Some(dst),
                    kind: sig.invoke_kind(),
                    owner: sig.get_owner().into(),
                    name: sig.get_name().into(),
                    desc: sig.get_descriptor().into(),
                    args,
                    return_type: ty,
                }
            };
            edits.construct(site, b, &fields, insert, stmt);
        }
        edits.apply(method);
    }

    fn expand_inputs(&self, b: &JirBlock, site: &Site, values: &mut Vec<Evidence>) {
        let (_, i) = site.pos;
        // When an inline wrapper stores a private delegate, its constructor
        // parameter may be captured on that delegate rather than on the outer object.
        let mut indirect = Vec::new();
        for v in values.iter() {
            let JirExpr::Local(id, JavaType::Object(ref name)) = v.value else {
                continue;
            };
            if !name.starts_with("__g2b_rt/impl/")
                && (!self.jdk.needs_constructor(name) || self.jdk.is_public_class(name))
            {
                continue;
            }
            let mut inner = None;
            for s in &b.get_stmts()[i + 1..] {
                if let JirStmt::StoreField {
                    object: JirExpr::Local(d, _),
                    value,
                    ..
                } = s
                    && *d == id
                    && value.get_type().is_reference()
                    && *value != v.value
                    && *value != JirExpr::ConstNull
                {
                    if inner.is_some() {
                        inner = None;
                        break;
                    }
                    if matches!(value, JirExpr::Local(..) | JirExpr::ConstString(_)) {
                        inner = Some(value.clone());
                    }
                }
            }
            if let Some(value) = inner {
                indirect.push(Evidence {
                    value,
                    field: v.field,
                    available: i,
                });
            }
        }
        // In a fused allocation the first word directly after the parent's
        // instance is another hub header. It is not an integer argument.
        if let Some((offset, name)) = self.fused_argument(site, values) {
            indirect.push(Evidence {
                value: JirExpr::NewObject(name),
                field: Some(offset),
                available: i,
            });
        }
        values.extend(indirect);
    }

    fn fused_argument(&self, site: &Site, values: &[Evidence]) -> Option<(usize, String)> {
        let native = self.native.as_ref()?;
        let size = self.types.get_min_concrete_instance_size(&site.owner)?;
        let word = values.iter().find(|e| e.field == Some(size))?;
        let JirExpr::ConstInt(header) = word.value else {
            return None;
        };
        let off = native
            .meta
            .get_heap()
            .decode_hub_from_header(header as u32)?;
        let child = native.meta.find_hub_by_offset(off)?;
        if child.is_array() || child.is_primitive() {
            return None;
        }
        let name = child.get_internal_name();
        if !self.jdk.is_concrete_class(&name) || !self.jdk.has_constructor_descriptor(&name, "()V")
        {
            return None;
        }
        let matches = self
            .jdk
            .allocation_constructors(&site.owner)
            .iter()
            .any(|sig| {
                sig.get_params().iter().any(|p| {
                    matches!(p, JavaType::Object(t)
                    if t != "java/lang/Object" && self.jdk.is_assignable_to(&name, t))
                })
            });
        matches.then_some((size, name))
    }
}
