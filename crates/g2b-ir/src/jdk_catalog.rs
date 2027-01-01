mod ct_sym;
mod factories;

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

use crate::{InvokeKind, JavaType};

fn internal_name(name: &str) -> Cow<'_, str> {
    if name.contains('.') {
        Cow::Owned(name.replace('.', "/"))
    } else {
        Cow::Borrowed(name)
    }
}

#[derive(Debug, Clone)]
pub struct JdkMethodSig {
    owner: String,
    name: String,
    descriptor: String,
    params: Vec<JavaType>,
    return_type: JavaType,
    is_static: bool,
    is_interface: bool,
    is_final: bool,
}

impl JdkMethodSig {
    pub fn get_owner(&self) -> &str {
        &self.owner
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_descriptor(&self) -> &str {
        &self.descriptor
    }

    pub fn get_params(&self) -> &[JavaType] {
        &self.params
    }

    pub fn get_return_type(&self) -> &JavaType {
        &self.return_type
    }

    pub fn is_static(&self) -> bool {
        self.is_static
    }

    pub fn is_interface(&self) -> bool {
        self.is_interface
    }

    pub fn invoke_kind(&self) -> InvokeKind {
        match (self.is_static, self.is_interface) {
            (true, true) => InvokeKind::StaticInterface,
            (true, false) => InvokeKind::Static,
            (false, true) => InvokeKind::Interface,
            (false, false) if self.name == "<init>" => InvokeKind::Special,
            (false, false) => InvokeKind::Virtual,
        }
    }
}

#[derive(Default)]
struct JdkClass {
    is_public: bool,
    is_interface: bool,
    is_abstract: bool,
    can_extend: bool,
    super_class: Option<String>,
    interfaces: Vec<String>,
    methods: HashMap<String, Vec<JdkMethodSig>>,
    protected_ctors: Vec<JdkMethodSig>,
}

/// An immutable index of a single Java release in a JDK ct.sym archive.
#[derive(Default)]
pub struct JdkSymbols {
    release: u16,
    classes: HashMap<String, JdkClass>,
    jmods_dir: Option<std::path::PathBuf>,
    // A simple name shared by multiple packages cannot identify a factory target.
    simple_names: HashMap<String, Option<String>>,
}

/// Convenience queries against the system JDK. Lifts use their own JdkSymbols
/// so concurrent lifts can target different archives and Java releases.
pub struct JdkApiCatalog;

impl JdkApiCatalog {
    pub(crate) fn system() -> &'static JdkSymbols {
        static SYSTEM: LazyLock<JdkSymbols> = LazyLock::new(|| {
            JdkSymbols::load(None, u16::MAX).unwrap_or_else(|err| {
                eprintln!("[g2b] {err}");
                JdkSymbols::default()
            })
        });
        &SYSTEM
    }

    pub fn resolve_public_call(
        owner: &str,
        name: &str,
        int_hints: &[Option<JavaType>],
        fp_hints: &[Option<JavaType>],
        raw_int_regs_hint: Option<usize>,
        raw_fp_regs_hint: Option<usize>,
        prefer_instance: Option<bool>,
    ) -> Option<JdkMethodSig> {
        Self::system().resolve_public_call(
            owner,
            name,
            int_hints,
            fp_hints,
            raw_int_regs_hint,
            raw_fp_regs_hint,
            prefer_instance,
        )
    }

    pub fn resolve_constructor(
        owner: &str,
        int_hints: &[Option<JavaType>],
        fp_hints: &[Option<JavaType>],
        raw_int_regs_hint: Option<usize>,
        raw_fp_regs_hint: Option<usize>,
    ) -> Option<JdkMethodSig> {
        Self::system().resolve_constructor(
            owner,
            int_hints,
            fp_hints,
            raw_int_regs_hint,
            raw_fp_regs_hint,
        )
    }

    pub fn has_public_constructor(owner: &str) -> bool {
        Self::system().has_public_constructor(owner)
    }

    pub fn has_public_method(owner: &str, name: &str) -> bool {
        Self::system().has_public_method(owner, name)
    }

    pub fn has_multiple_overloads(owner: &str, name: &str) -> bool {
        Self::system().has_multiple_overloads(owner, name)
    }

    pub fn resolve_override_signature(
        ancestors: &[String],
        name: &str,
        max_observed_params: usize,
        allow_object_methods: bool,
    ) -> Option<(Vec<JavaType>, JavaType)> {
        Self::system().resolve_override_signature(
            ancestors,
            name,
            max_observed_params,
            allow_object_methods,
        )
    }

    pub fn resolve_simple_jdk_class(simple_name: &str) -> Option<&'static str> {
        Self::system().resolve_simple_jdk_class(simple_name)
    }

    pub fn parse_method_descriptor(desc: &str) -> (Vec<JavaType>, JavaType) {
        ct_sym::parse_descriptor(&noak::MString::from(desc))
            .unwrap_or_else(|_| (Vec::new(), JavaType::Void))
    }
}

impl JdkSymbols {
    pub fn release(&self) -> u16 {
        self.release
    }

    // ct.sym omits implementation classes such as private iterators. Use the
    // image only for their inheritance edges. The callable methods must still
    // come from a public ancestor in the selected Java release.
    pub(crate) fn link_runtime_classes(&mut self, hubs: &[g2b_svm::DynamicHubInfo]) {
        let packages: HashSet<_> = self
            .classes
            .keys()
            .filter_map(|name| {
                name.rsplit_once('/')
                    .map(|(package, _)| package.replace('/', "."))
            })
            .collect();
        for hub in hubs {
            if hub.is_array() || hub.is_primitive() || hub.get_modifiers() & 0x0001 != 0 {
                continue;
            }
            let Some((package, _)) = hub.get_name().rsplit_once('.') else {
                continue;
            };
            if packages.contains(package) {
                self.classes
                    .entry(hub.get_internal_name().replace("$$Lambda/", "$$Lambda_"))
                    .or_insert_with(|| JdkClass {
                        is_interface: hub.is_interface(),
                        super_class: hub.get_super_name().map(|s| s.replace('.', "/")),
                        interfaces: hub
                            .get_interfaces()
                            .iter()
                            .map(|s| s.replace('.', "/"))
                            .collect(),
                        ..JdkClass::default()
                    });
            }
        }
    }

    pub fn contains_class(&self, owner: &str) -> bool {
        self.classes
            .contains_key(self.normalize_jdk_owner(owner).as_ref())
    }

    pub fn resolve_simple_jdk_class(&self, simple_name: &str) -> Option<&str> {
        self.simple_names.get(simple_name)?.as_deref()
    }

    // Inlining can leave a private wrapper allocation in place of an interface
    // factory. Only use a unique, public, zero-argument instance method whose
    // result is an interface the wrapper actually implements in this image.
    pub(crate) fn wrapper_factory(&self, receiver: &str, wrapper: &str) -> Option<&JdkMethodSig> {
        let receiver = self.classes.get(receiver)?;
        let wrapper = self.classes.get(wrapper)?;
        if !receiver.is_public
            || !receiver.is_interface
            || wrapper.is_public
            || wrapper.is_interface
        {
            return None;
        }
        let mut matches = receiver.methods.values().flatten().filter(|m| {
            !m.is_static
                && m.params.is_empty()
                && matches!(&m.return_type, JavaType::Object(result)
                    if wrapper.interfaces.contains(result)
                        && self.classes.get(result).is_some_and(|c| c.is_public && c.is_interface))
        });
        let factory = matches.next()?;
        matches.next().is_none().then_some(factory)
    }

    pub fn has_public_constructor(&self, owner: &str) -> bool {
        self.constructors(owner).is_some()
    }

    pub(crate) fn has_constructor_descriptor(&self, owner: &str, desc: &str) -> bool {
        self.constructors(owner)
            .is_some_and(|methods| methods.iter().any(|m| m.descriptor == desc))
    }

    fn constructors(&self, owner: &str) -> Option<&[JdkMethodSig]> {
        let class = self.classes.get(internal_name(owner).as_ref())?;
        class.methods.get("<init>").map(Vec::as_slice)
    }

    pub fn resolve_constructor(
        &self,
        owner: &str,
        int_hints: &[Option<JavaType>],
        fp_hints: &[Option<JavaType>],
        raw_int_regs_hint: Option<usize>,
        raw_fp_regs_hint: Option<usize>,
    ) -> Option<JdkMethodSig> {
        Self::pick_best_overload(
            self.constructors(owner)?.iter().collect(),
            int_hints,
            fp_hints,
            raw_int_regs_hint,
            raw_fp_regs_hint,
            None,
        )
    }

    pub fn has_public_method(&self, owner: &str, name: &str) -> bool {
        if name == "<init>" {
            return self.has_public_constructor(owner);
        }
        !self
            .candidates(&self.normalize_jdk_owner(owner), name, false)
            .is_empty()
    }

    pub fn has_multiple_overloads(&self, owner: &str, name: &str) -> bool {
        if name == "<init>" {
            return self
                .constructors(owner)
                .is_some_and(|ctors| ctors.len() > 1);
        }
        self.candidates(&self.normalize_jdk_owner(owner), name, true)
            .len()
            > 1
    }

    /// A private adapter can reveal a parameter erased to Object at the call
    /// site. Require one exact public overload among the adapter's callees.
    pub(crate) fn wrapped_argument_overload(
        &self,
        owner: &str,
        name: &str,
        callees: &HashSet<String>,
    ) -> Option<&JdkMethodSig> {
        let class = self.classes.get(internal_name(owner).as_ref())?;
        if !class.is_public || name == "<init>" {
            return None;
        }
        let mut matches = class.methods.get(name)?.iter().filter(|m| {
            !m.is_static
                && matches!(m.params.as_slice(), [JavaType::Object(arg)]
                    if arg != "java/lang/Object" && callees.contains(arg))
        });
        let first = matches.next()?;
        matches.next().is_none().then_some(first)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn resolve_public_call(
        &self,
        owner: &str,
        name: &str,
        int_hints: &[Option<JavaType>],
        fp_hints: &[Option<JavaType>],
        raw_int_regs_hint: Option<usize>,
        raw_fp_regs_hint: Option<usize>,
        prefer_instance: Option<bool>,
    ) -> Option<JdkMethodSig> {
        if name == "<init>" {
            return self.resolve_constructor(
                owner,
                int_hints,
                fp_hints,
                raw_int_regs_hint,
                raw_fp_regs_hint,
            );
        }
        // A native callee can be named after the hidden base that implements
        // a public method. Prefer the actual receiver over a runtime type alias.
        let raw = internal_name(owner);
        let owner = match int_hints.first() {
            Some(Some(JavaType::Object(receiver)))
                if self.classes.get(raw.as_ref()).is_some_and(|c| !c.is_public)
                    && self.classes.get(receiver).is_some_and(|c| {
                        c.is_public && c.super_class.as_deref() == Some(raw.as_ref())
                    }) =>
            {
                Cow::Borrowed(receiver.as_str())
            }
            _ => self.normalize_jdk_owner(owner),
        };
        let mut method = Self::pick_best_overload(
            self.candidates(&owner, name, true),
            int_hints,
            fp_hints,
            raw_int_regs_hint,
            raw_fp_regs_hint,
            prefer_instance,
        )?;
        // A public class can inherit a public member of a package-private
        // superclass (e.g. StringBuilder.substring). Link via the public owner.
        if !self.classes.get(&method.owner)?.is_public {
            method.is_interface = self.classes.get(owner.as_ref())?.is_interface;
            method.owner = owner.into_owned();
        }
        Some(method)
    }

    fn candidates(&self, owner: &str, name: &str, include_object: bool) -> Vec<&JdkMethodSig> {
        let Some(root) = self.classes.get(owner) else {
            return Vec::new();
        };
        let mut found: Vec<&JdkMethodSig> = Vec::new();
        let mut queue = vec![owner];
        let mut i = 0;
        while i < queue.len() {
            let current = queue[i];
            i += 1;
            let Some(class) = self.classes.get(current) else {
                continue;
            };
            if (class.is_public || root.is_public)
                && let Some(methods) = class.methods.get(name)
            {
                for method in methods {
                    if current != owner
                        && method.is_static
                        && (method.is_interface || !root.is_public)
                    {
                        continue;
                    }
                    // Keep the nearest declaration for overrides and covariant returns.
                    if !found.iter().any(|m| m.params == method.params) {
                        found.push(method);
                    }
                }
            }
            for parent in class.super_class.iter().chain(&class.interfaces) {
                if parent != "java/lang/Object" && !queue.contains(&parent.as_str()) {
                    queue.push(parent);
                }
            }
        }
        if found.is_empty()
            && include_object
            && root.is_public
            && owner != "java/lang/Object"
            && let Some(methods) = self
                .classes
                .get("java/lang/Object")
                .and_then(|c| c.methods.get(name))
        {
            found.extend(methods);
        }
        found
    }

    pub fn resolve_override_signature(
        &self,
        ancestors: &[String],
        name: &str,
        max_observed_params: usize,
        allow_object_methods: bool,
    ) -> Option<(Vec<JavaType>, JavaType)> {
        if name == "<init>" {
            return None;
        }
        let mut matched: Option<&JdkMethodSig> = None;
        let object = allow_object_methods.then_some("java/lang/Object");
        for ancestor in ancestors.iter().map(String::as_str).chain(object) {
            let ancestor = self.normalize_jdk_owner(ancestor);
            if ancestor == "java/lang/Object" && !allow_object_methods {
                continue;
            }
            for method in self.candidates(&ancestor, name, false) {
                if method.is_static || method.is_final || method.params.len() < max_observed_params
                {
                    continue;
                }
                if matched.is_some_and(|m| m.descriptor != method.descriptor) {
                    return None;
                }
                matched = Some(method);
            }
        }
        matched.map(|m| (m.params.clone(), m.return_type.clone()))
    }

    fn normalize_jdk_owner<'a>(&self, owner: &'a str) -> Cow<'a, str> {
        let internal = internal_name(owner);
        if let Some(alias) = crate::types::jdk_call_alias(&internal)
            && self.classes.contains_key(alias)
            && !self
                .classes
                .get(internal.as_ref())
                .is_some_and(|c| c.is_public)
        {
            return Cow::Borrowed(alias);
        }
        internal
    }

    fn pick_best_overload(
        candidates: Vec<&JdkMethodSig>,
        int_hints: &[Option<JavaType>],
        fp_hints: &[Option<JavaType>],
        raw_int_regs_hint: Option<usize>,
        raw_fp_regs_hint: Option<usize>,
        prefer_instance: Option<bool>,
    ) -> Option<JdkMethodSig> {
        if candidates.is_empty() {
            return None;
        }
        if candidates.len() == 1 {
            return candidates.into_iter().next().cloned();
        }

        let mut best_score = i32::MIN;
        let mut best: Option<&JdkMethodSig> = None;

        for cand in candidates {
            let mut score = 0i32;
            if let Some(inst) = prefer_instance {
                if (!cand.is_static) == inst {
                    score += 40;
                } else {
                    score -= 40;
                }
            }

            let receiver_slot = usize::from(!cand.is_static && cand.name != "<init>");
            let cand_fp_count = cand
                .params
                .iter()
                .filter(|p| matches!(p, JavaType::Float | JavaType::Double))
                .count();
            let cand_int_count = cand.params.len() - cand_fp_count + receiver_slot;

            if let Some(exp_int) = raw_int_regs_hint {
                if cand_int_count == exp_int {
                    score += 55;
                } else {
                    score -= 40 * (cand_int_count.abs_diff(exp_int) as i32);
                }
            }
            if let Some(exp_fp) = raw_fp_regs_hint {
                if cand_fp_count == exp_fp {
                    score += 55;
                } else {
                    score -= 40 * (cand_fp_count.abs_diff(exp_fp) as i32);
                }
            }

            let mut int_i = receiver_slot;
            let mut fp_i = 0usize;
            let mut matched_all = true;
            for pty in &cand.params {
                let hint_opt = if matches!(pty, JavaType::Float | JavaType::Double) {
                    let h = fp_hints.get(fp_i).and_then(|o| o.as_ref());
                    fp_i += 1;
                    h
                } else {
                    let h = int_hints.get(int_i).and_then(|o| o.as_ref());
                    int_i += 1;
                    h
                };
                match hint_opt {
                    Some(hint) => {
                        if hint == pty {
                            score += 32;
                        } else if hint.is_int_like() && pty.is_int_like() {
                            score += 22;
                        } else if hint.is_reference() && pty.is_reference() {
                            if matches!(pty, JavaType::Object(cls) if cls == "java/lang/Object") {
                                score += 12;
                            } else {
                                score += 16;
                            }
                        } else {
                            score -= 28;
                            matched_all = false;
                        }
                    }
                    None => {
                        score -= 8;
                        matched_all = false;
                    }
                }
            }
            if matched_all {
                score += 10;
            }
            score -= (cand.params.len() as i32) * 2;
            if cand
                .params
                .iter()
                .any(|p| matches!(p, JavaType::Object(cls) if cls == "java/lang/String"))
            {
                score += 3;
            }

            if score > best_score {
                best_score = score;
                best = Some(cand);
            }
        }
        best.cloned()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_adapter_requires_one_unambiguous_public_overload() {
        let Some(path) = std::env::var_os("G2B_CT_SYM") else {
            return;
        };
        let jdk = JdkSymbols::from_ct_sym(path, 21).unwrap();
        let resolve = |calls: &[&str]| {
            let callees = calls.iter().map(|s| s.to_string()).collect();
            jdk.wrapped_argument_overload("java.lang.Throwable", "printStackTrace", &callees)
                .map(JdkMethodSig::get_descriptor)
        };
        let stream = "java/io/PrintStream";
        let writer = "java/io/PrintWriter";
        assert_eq!(
            resolve(&[stream, "java/lang/Object"]),
            Some("(Ljava/io/PrintStream;)V")
        );
        assert_eq!(resolve(&[writer]), Some("(Ljava/io/PrintWriter;)V"));
        assert_eq!(resolve(&[stream, writer]), None);
        assert_eq!(resolve(&["java/lang/Object"]), None);
    }
}
