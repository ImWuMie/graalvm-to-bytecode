use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufReader, Read};

use noak::reader::Class;
use noak::reader::attributes::{Code, RawInstruction};
use zip::ZipArchive;

use super::{JdkMethodSig, JdkSymbols};
use crate::JavaType;

impl JdkSymbols {
    /// An inlined private implementation with no public construction API must
    /// retain its captured state and methods. Lift the image's implementation
    /// into our namespace instead of accessing private platform classes.
    pub(crate) fn implementation_names<'a>(
        &self,
        meta: &g2b_svm::SvmMetadata,
        cfgs: impl Iterator<Item = &'a crate::MachineCfg>,
    ) -> HashMap<String, String> {
        let mut targets = HashMap::new();
        for a in cfgs
            .flat_map(|cfg| cfg.get_blocks())
            .filter_map(|b| b.tlab_alloc.as_ref())
        {
            for hub in
                std::iter::once(&a.hub_name).chain(a.extra_allocs.iter().map(|e| &e.hub_name))
            {
                let raw = hub.replace('.', "/").replace("$$Lambda/", "$$Lambda_");
                if self
                    .classes
                    .get(&raw)
                    .is_some_and(|c| !c.is_public && !c.is_interface)
                {
                    targets.insert(raw, hub.as_str());
                }
            }
        }
        let factories = self.allocation_factories(&targets.keys().cloned().collect());
        let mut names = HashMap::new();
        let mut pending: Vec<_> = targets
            .into_iter()
            .filter(|(n, _)| !factories.contains_key(n))
            .map(|(_, n)| n.to_owned())
            .collect();
        while let Some(n) = pending.pop() {
            if names.contains_key(&n) {
                continue;
            }
            let Some(hub) = meta.find_hub_by_name(&n) else {
                continue;
            };
            // A sealed platform superclass cannot be implemented in an
            // unnamed module. Only its permitted implementation may inherit it.
            if hub
                .get_super_name()
                .and_then(|s| self.classes.get(&s.replace('.', "/")))
                .is_some_and(|c| c.is_public && !c.can_extend)
            {
                continue;
            }
            let mut relocated = format!("__g2b_rt.impl.{}", n.replace("$$Lambda/", "$$Lambda_"));
            while meta.find_hub_by_name(&relocated).is_some() {
                relocated.push('_');
            }
            if let Some(parent) = hub.get_super_name()
                && self
                    .classes
                    .get(&parent.replace('.', "/"))
                    .is_some_and(|c| !c.is_public)
            {
                pending.push(parent.to_owned());
            }
            names.insert(n, relocated);
        }
        names
    }

    pub(crate) fn is_public_class(&self, owner: &str) -> bool {
        self.classes.get(owner).is_some_and(|c| c.is_public)
    }

    pub(crate) fn is_concrete_class(&self, owner: &str) -> bool {
        self.classes
            .get(owner)
            .is_some_and(|c| c.is_public && !c.is_interface && !c.is_abstract)
    }

    pub(crate) fn requires_subclass(&self, owner: &str) -> bool {
        self.is_concrete_class(owner)
            && self.classes[owner].can_extend
            && self.constructors(owner).is_none()
            && !self.classes[owner].protected_ctors.is_empty()
    }

    pub(crate) fn needs_constructor(&self, owner: &str) -> bool {
        self.classes.contains_key(owner)
            && (!self.is_concrete_class(owner) || !self.has_constructor_descriptor(owner, "()V"))
    }

    // The emitter already handles boxed primitive allocations. Their String
    // constructors are never evidence of a wrapper's captured primitive.
    pub(crate) fn boxes_primitive(&self, owner: &str) -> bool {
        let Some(class) = self.classes.get(owner) else {
            return false;
        };
        class.methods.get("valueOf").into_iter().flatten().any(|m| {
            m.is_static
                && m.params.len() == 1
                && !m.params[0].is_reference()
                && matches!(&m.return_type, JavaType::Object(r) if r==owner)
                && self
                    .allocation_constructors(owner)
                    .iter()
                    .any(|c| c.params == m.params)
        })
    }

    pub(crate) fn super_constructors(&self, owner: &str) -> Option<Vec<&JdkMethodSig>> {
        let class = self.classes.get(owner)?;
        if !class.is_public || class.is_interface {
            return None;
        }
        let mut constructors: Vec<_> = self
            .constructors(owner)
            .unwrap_or_default()
            .iter()
            .chain(&class.protected_ctors)
            .collect();
        constructors.sort_unstable_by_key(|m| &m.descriptor);
        Some(constructors)
    }

    pub(crate) fn allocation_constructors(&self, owner: &str) -> &[JdkMethodSig] {
        if self.is_concrete_class(owner) {
            self.constructors(owner).unwrap_or_default()
        } else {
            &[]
        }
    }

    pub(crate) fn is_assignable_to(&self, owner: &str, parent: &str) -> bool {
        if owner == parent || parent == "java/lang/Object" {
            return true;
        }
        let mut queue = vec![owner];
        let mut index = 0;
        while index < queue.len() {
            let current = queue[index];
            index += 1;
            let Some(class) = self.classes.get(current) else {
                continue;
            };
            for ancestor in class.super_class.iter().chain(&class.interfaces) {
                if ancestor == parent {
                    return true;
                }
                if !queue.contains(&ancestor.as_str()) {
                    queue.push(ancestor);
                }
            }
        }
        false
    }

    // ct.sym deliberately has no Code attributes. When the same installation
    // includes JMODs, use actual allocation instructions to disambiguate views
    // such as keySet and entrySet, whose public descriptors are identical.
    // JMODs only give evidence. Every emitted descriptor comes from ct.sym.
    pub(crate) fn allocation_factories(
        &self,
        targets: &HashSet<String>,
    ) -> HashMap<String, Vec<JdkMethodSig>> {
        let mut factories: HashMap<String, Vec<JdkMethodSig>> = HashMap::new();
        let mut owners = HashSet::new();
        for target in targets {
            if !self.allocation_constructors(target).is_empty() {
                continue;
            }
            let outer = target.split('$').next().unwrap();
            if let Some(class) = self.classes.get(outer) {
                owners.insert(format!("classes/{outer}.class"));
                if class.is_public {
                    let candidates = self.enclosing_factories(target, outer, class);
                    if !candidates.is_empty() {
                        factories.insert(target.clone(), candidates);
                    }
                }
            }
            if let Some((enclosing, _)) = target.rsplit_once('$') {
                owners.insert(format!("classes/{enclosing}.class"));
                if !factories.contains_key(target) && !self.is_public_class(enclosing) {
                    let mut delegates = Vec::new();
                    let mut seen = HashSet::new();
                    let mut queue = vec![enclosing];
                    while let Some(t) = queue.pop() {
                        if !seen.insert(t) {
                            continue;
                        }
                        if let Some(sig) = self.wrapper_factory(t, target) {
                            delegates.push(sig.clone());
                        }
                        if let Some(c) = self.classes.get(t) {
                            queue.extend(
                                c.interfaces
                                    .iter()
                                    .chain(&c.super_class)
                                    .map(String::as_str),
                            );
                        }
                    }
                    if !delegates.is_empty()
                        && delegates.iter().all(|m| {
                            m.name == delegates[0].name && m.descriptor == delegates[0].descriptor
                        })
                    {
                        factories.insert(target.clone(), delegates);
                    }
                }
            }
        }
        if owners.is_empty() {
            return factories;
        }
        let mut proven = HashMap::new();
        if let Some(dir) = &self.jmods_dir
            && let Ok(entries) = dir.read_dir()
        {
            let mut files: Vec<_> = entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|ext| ext == "jmod"))
                .collect();
            files.sort_unstable();
            let packages: HashSet<_> = owners
                .iter()
                .filter_map(|s| s.rsplit_once('/').map(|p| p.0))
                .collect();
            let mut buf = Vec::new();
            for path in files {
                let Ok(file) = File::open(path) else { continue };
                let Ok(mut module) = ZipArchive::new(BufReader::new(file)) else {
                    continue;
                };
                let names: Vec<_> = module
                    .file_names()
                    .filter(|n| {
                        n.ends_with(".class")
                            && n.rsplit_once('/')
                                .is_some_and(|(pkg, _)| packages.contains(pkg))
                    })
                    .map(str::to_owned)
                    .collect();
                for name in names {
                    let Ok(entry) = module.by_name(&name) else {
                        continue;
                    };
                    buf.clear();
                    if entry.take(16 * 1024 * 1024).read_to_end(&mut buf).is_err() {
                        continue;
                    }
                    if let Ok(class) = Class::new(&buf) {
                        self.collect_factories(&class, targets, &mut proven);
                    }
                }
            }
        }
        factories.extend(proven);
        for candidates in factories.values_mut() {
            candidates.sort_unstable_by(|a, b| {
                (&a.owner, &a.name, &a.descriptor).cmp(&(&b.owner, &b.name, &b.descriptor))
            });
            candidates.dedup_by(|a, b| {
                a.owner == b.owner && a.name == b.name && a.descriptor == b.descriptor
            });
        }
        factories
    }

    // Without Code attributes only keep a unique family of construction
    // methods. A matching implementation suffix disambiguates views with
    // equal descriptors. Do not pick an arbitrary factory by iteration order.
    fn enclosing_factories(
        &self,
        target: &str,
        outer: &str,
        class: &super::JdkClass,
    ) -> Vec<JdkMethodSig> {
        let suffix = target
            .rsplit('$')
            .next()
            .unwrap_or_default()
            .to_ascii_lowercase();
        let mut methods = Vec::new();
        for m in class.methods.values().flatten() {
            let Some(ret) = Self::factory_result(m) else {
                continue;
            };
            if !self.is_assignable_to(target, ret)
                || (target == outer && target != ret)
                || (m.is_static && m.params.is_empty())
                || (!m.is_static && self.is_assignable_to(target, outer))
            {
                continue;
            }
            let name = m.name.to_ascii_lowercase();
            let split = m.name.find(|c: char| c.is_ascii_uppercase());
            let named = target != outer
                && (suffix == name
                    || suffix.ends_with(&name)
                    || suffix.starts_with(&name)
                    || name.ends_with(&suffix)
                    || split.is_some_and(|i| {
                        suffix.starts_with(&name[..i]) && suffix.ends_with(&name[i..])
                    }));
            if !m.is_static && !m.params.is_empty() && !named {
                continue;
            }
            let direct = self
                .classes
                .get(target)
                .is_some_and(|c| c.interfaces.iter().any(|n| n == ret));
            methods.push((m, (ret == target, suffix == name, named, direct)));
        }
        if let Some(rank) = methods.iter().map(|(_, rank)| *rank).max() {
            methods.retain(|(_, r)| *r == rank);
        }
        let best: Vec<_> = methods
            .iter()
            .filter_map(|(m, _)| {
                let ret = Self::factory_result(m)?;
                let less_specific = methods.iter().any(|(other, _)| {
                    Self::factory_result(other)
                        .is_some_and(|r| r != ret && self.is_assignable_to(r, ret))
                });
                (!less_specific).then(|| (*m).clone())
            })
            .collect();
        if target != outer && best.iter().any(|m| m.name != best[0].name) {
            return vec![];
        }
        best
    }

    fn factory_result(method: &JdkMethodSig) -> Option<&str> {
        match &method.return_type {
            JavaType::Object(name) if name != "java/lang/Object" => Some(name),
            _ => None,
        }
    }

    fn collect_factories(
        &self,
        class: &Class<'_>,
        targets: &HashSet<String>,
        factories: &mut HashMap<String, Vec<JdkMethodSig>>,
    ) {
        let pool = class.pool();
        let Ok(class_name) = pool.retrieve(class.this_class()) else {
            return;
        };
        let owner = class_name.name.display().to_string();
        if !self.is_public_class(&owner) {
            return;
        }
        for method in class.methods().into_iter().flatten() {
            let Ok(Some(code)) = method.attributes().find_attribute::<Code>(pool) else {
                continue;
            };
            for (_, ins) in code.raw_instructions().flatten() {
                let RawInstruction::New { index } = ins else {
                    continue;
                };
                let Ok(allocated) = pool.retrieve(index) else {
                    continue;
                };
                let concrete = allocated.name.display().to_string();
                if !targets.contains(&concrete)
                    || !self.allocation_constructors(&concrete).is_empty()
                {
                    continue;
                }
                let (Ok(name), Ok(desc)) = (
                    pool.retrieve(method.name()),
                    pool.retrieve(method.descriptor()),
                ) else {
                    continue;
                };
                let name = name.display().to_string();
                let desc = desc.display().to_string();
                if name.starts_with('<') {
                    continue;
                }
                let Some(call) = self.candidates(&owner, &name, false).into_iter().find(|m| {
                    self.is_public_class(&m.owner)
                        && m.descriptor == desc
                        && Self::factory_result(m)
                            .is_some_and(|r| self.is_assignable_to(&concrete, r))
                        && (m.is_static || !self.is_assignable_to(&concrete, &m.owner))
                }) else {
                    continue;
                };
                factories.entry(concrete).or_default().push(call.clone());
            }
        }
    }
}
