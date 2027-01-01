use std::io::{Cursor, Write};

use noak::writer::ClassWriter;
use noak::{AccessFlags as Flags, Version};
use zip::ZipWriter;
use zip::write::SimpleFileOptions;

use super::{JdkSymbols, find_ct_sym};
use crate::{InvokeKind, JavaType};

fn signature(
    owner: &str,
    flags: Flags,
    parent: &str,
    interfaces: &[&str],
    methods: &[(Flags, &str, &str)],
) -> Vec<u8> {
    ClassWriter::new()
        .version(Version::V17)
        .unwrap()
        .access_flags(flags)
        .unwrap()
        .this_class(owner)
        .unwrap()
        .super_class(parent)
        .unwrap()
        .interfaces(|writer| {
            for &interface in interfaces {
                writer.begin(|w| w.interface(interface))?;
            }
            Ok(())
        })
        .unwrap()
        .fields(|_| Ok(()))
        .unwrap()
        .methods(|writer| {
            for &(access, name, desc) in methods {
                writer.begin(|w| {
                    w.access_flags(access)?
                        .name(name)?
                        .descriptor(desc)?
                        .attributes(|_| Ok(()))
                })?;
            }
            Ok(())
        })
        .unwrap()
        .attributes(|_| Ok(()))
        .unwrap()
        .into_bytes()
        .unwrap()
}

fn archive(entries: &[(&str, &[u8])]) -> Vec<u8> {
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    for &(name, bytes) in entries {
        zip.start_file(name, SimpleFileOptions::default()).unwrap();
        zip.write_all(bytes).unwrap();
    }
    zip.finish().unwrap().into_inner()
}

const PUBLIC: Flags = Flags::PUBLIC;
const OBJECT: &str = "java/lang/Object";

#[test]
fn picks_one_release_including_shared_stubs_and_ignores_markers() {
    let old = signature("p/Api", PUBLIC, OBJECT, &[], &[(PUBLIC, "before", "()V")]);
    let new = signature("p/Api", PUBLIC, OBJECT, &[], &[(PUBLIC, "after", "()I")]);
    let shared = signature("p/Shared", PUBLIC, OBJECT, &[], &[]);
    let zip = archive(&[
        ("89/test.module/p/Api.sig", &old),
        ("AB/test.module/p/Api.sig", &new),
        ("89AB/test.module/p/Shared.sig", &shared),
        ("B/test.module/module-info.sig", b"ignored"),
        ("B/test.module/p/package-info.sig", b"ignored"),
        ("C/system-modules", b"ignored"),
        ("D/test.module/p/Api.sig", b"corrupt future version"),
    ]);
    let java8 = JdkSymbols::read_archive(Cursor::new(&zip), 8).unwrap();
    let java12 = JdkSymbols::read_archive(Cursor::new(&zip), 12).unwrap();
    assert_eq!(java8.release(), 8);
    assert_eq!(java12.release(), 11);
    assert!(java8.contains_class("p.Shared") && java12.contains_class("p/Shared"));
    assert!(java8.has_public_method("p/Api", "before"));
    assert!(!java8.has_public_method("p/Api", "after"));
    assert!(!java12.has_public_method("p.Api", "before"));
    assert!(java12.has_public_method("p.Api", "after"));
    assert!(JdkSymbols::read_archive(Cursor::new(&zip), 7).is_err());
}

#[test]
fn indexes_public_api_and_resolves_overloads_without_inheriting_constructors() {
    let base = signature(
        "p/Base",
        PUBLIC,
        OBJECT,
        &[],
        &[
            (PUBLIC, "<init>", "(I)V"),
            (PUBLIC, "compute", "(I)J"),
            (PUBLIC | Flags::FINAL, "fixed", "()V"),
            (Flags::PRIVATE, "privateMethod", "()V"),
            (Flags::PROTECTED, "protectedMethod", "()V"),
            (PUBLIC | Flags::SYNTHETIC, "synthetic", "()V"),
            (PUBLIC | Flags::BRIDGE, "bridge", "()V"),
        ],
    );
    let child = signature(
        "p/Child",
        PUBLIC,
        "p/Base",
        &[],
        &[(PUBLIC, "compute", "(D)F")],
    );
    let hidden = signature(
        "p/Hidden",
        Flags::empty(),
        "p/Base",
        &[],
        &[(PUBLIC, "secret", "()V")],
    );
    let visible = signature("p/Visible", PUBLIC, "p/Hidden", &[], &[]);
    let other = signature("q/Base", PUBLIC, OBJECT, &[], &[]);
    let zip = archive(&[
        ("H/p/Base.sig", &base),
        ("H/p/Child.sig", &child),
        ("H/p/Hidden.sig", &hidden),
        ("H/p/Visible.sig", &visible),
        ("H/q/Base.sig", &other),
    ]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    assert_eq!(jdk.resolve_simple_jdk_class("Base"), None);
    assert_eq!(jdk.resolve_simple_jdk_class("Hidden"), None);
    assert_eq!(jdk.resolve_simple_jdk_class("Child"), Some("p/Child"));
    for name in ["privateMethod", "protectedMethod", "synthetic", "bridge"] {
        assert!(!jdk.has_public_method("p/Base", name));
    }
    assert!(!jdk.has_public_method("p/Hidden", "secret"));
    let inherited = jdk
        .resolve_public_call("p/Visible", "secret", &[], &[], None, None, None)
        .unwrap();
    assert_eq!(inherited.get_owner(), "p/Visible");
    let receiver = [Some(JavaType::Object("p/Visible".into()))];
    let inherited = jdk
        .resolve_public_call("p.Hidden", "secret", &receiver, &[], None, None, Some(true))
        .unwrap();
    assert_eq!(inherited.get_owner(), "p/Visible");
    assert!(
        jdk.resolve_public_call("p.Hidden", "secret", &[], &[], None, None, None)
            .is_none()
    );
    assert!(jdk.has_public_method("p/Hidden", "fixed"));
    assert!(jdk.has_public_constructor("p.Base"));
    assert!(!jdk.has_public_constructor("p/Child"));
    assert!(!jdk.has_public_method("p/Child", "<init>"));
    assert!(!jdk.has_constructor_descriptor("p/Base", "()V"));
    let ctor = jdk
        .resolve_constructor("p/Base", &[], &[], Some(1), None)
        .unwrap();
    assert_eq!(ctor.get_descriptor(), "(I)V");
    assert_eq!(ctor.invoke_kind(), InvokeKind::Special);
    assert!(jdk.has_multiple_overloads("p/Child", "compute"));
    let call = jdk
        .resolve_public_call("p.Child", "compute", &[], &[], Some(2), Some(0), Some(true))
        .unwrap();
    assert_eq!(call.get_descriptor(), "(I)J");
    assert_eq!(call.get_owner(), "p/Base");
    let call = jdk
        .resolve_public_call(
            "p/Child",
            "compute",
            &[],
            &[Some(JavaType::Double)],
            Some(1),
            Some(1),
            None,
        )
        .unwrap();
    assert_eq!(call.get_descriptor(), "(D)F");
    for name in ["compute", "fixed", "<init>"] {
        assert!(
            jdk.resolve_override_signature(&["p/Child".into()], name, 0, false)
                .is_none()
        );
    }
}

#[test]
fn derives_inherited_interface_signatures_from_the_constant_pool() {
    let interface = signature(
        "p/Callback",
        PUBLIC | Flags::INTERFACE | Flags::ABSTRACT,
        OBJECT,
        &[],
        &[
            (
                PUBLIC | Flags::ABSTRACT,
                "accept",
                "([[ILp/Event;)[[Ljava/lang/String;",
            ),
            (PUBLIC | Flags::STATIC, "create", "()Lp/Callback;"),
        ],
    );
    let child = signature(
        "p/Special",
        PUBLIC | Flags::INTERFACE | Flags::ABSTRACT,
        OBJECT,
        &["p/Callback"],
        &[],
    );
    let zip = archive(&[
        ("L/api/p/Callback.sig", &interface),
        ("L/api/p/Special.sig", &child),
    ]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 21).unwrap();
    let create = jdk
        .resolve_public_call("p.Callback", "create", &[], &[], None, None, None)
        .unwrap();
    assert!(create.is_interface() && create.is_static());
    assert_eq!(create.invoke_kind(), InvokeKind::StaticInterface);
    assert!(!jdk.has_public_method("p/Special", "create"));
    assert!(
        jdk.resolve_override_signature(&["p/Callback".into()], "create", 0, false)
            .is_none()
    );
    let accept = jdk
        .resolve_public_call("p/Special", "accept", &[], &[], None, None, None)
        .unwrap();
    assert_eq!(accept.invoke_kind(), InvokeKind::Interface);
    assert_eq!(accept.get_owner(), "p/Callback");
    let ancestors = ["p/Special".into()];
    let (params, ret) = jdk
        .resolve_override_signature(&ancestors, "accept", 2, false)
        .unwrap();
    assert_eq!(
        params,
        [
            JavaType::from_descriptor("[[I"),
            JavaType::Object("p/Event".into())
        ]
    );
    assert_eq!(ret, JavaType::from_descriptor("[[Ljava/lang/String;"));
    assert!(
        jdk.resolve_override_signature(&ancestors, "accept", 3, false)
            .is_none()
    );
}

#[test]
fn private_runtime_types_use_only_public_ancestor_signatures() {
    let interface = signature(
        "p/Cursor",
        PUBLIC | Flags::INTERFACE | Flags::ABSTRACT,
        OBJECT,
        &[],
        &[
            (PUBLIC | Flags::ABSTRACT, "moveNext", "()Z"),
            (PUBLIC | Flags::STATIC, "factory", "()Lp/Cursor;"),
        ],
    );
    let zip = archive(&[("H/api/p/Cursor.sig", &interface)]);
    let mut jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let hub = |name: &str, modifiers| {
        g2b_svm::DynamicHubInfo::new(
            0,
            name.into(),
            Some("java.lang.Object".into()),
            None,
            None,
            None,
            None,
            modifiers,
            0,
            g2b_svm::LayoutEncoding::new(16),
            0,
            vec!["p.Cursor".into()],
            vec![],
            None,
            None,
        )
    };
    jdk.link_runtime_classes(&[
        hub("p.Container$PrivateCursor", 0),
        hub("p.FutureApi", 1),
        hub("app.Impl", 0),
    ]);
    let owner = "p.Container$PrivateCursor";
    let call = jdk
        .resolve_public_call(owner, "moveNext", &[], &[], None, None, None)
        .unwrap();
    assert_eq!(call.get_owner(), "p/Cursor");
    assert_eq!(call.invoke_kind(), InvokeKind::Interface);
    assert!(!jdk.has_public_method(owner, "factory"));
    assert!(!jdk.has_public_constructor(owner));
    assert!(!jdk.contains_class("p.FutureApi"));
    assert!(!jdk.contains_class("app.Impl"));
}

#[test]
fn only_pairs_constructors_declared_by_the_selected_release() {
    use crate::jir::{BlockId, LocalId};
    use crate::{
        JirBlock, JirClass, JirExpr, JirLocal, JirMethod, JirOptimizePass, JirStmt, JirTerminator,
        MethodSignature,
    };

    let owner = "java/lang/StringBuilder";
    let with_arg = signature(owner, PUBLIC, OBJECT, &[], &[(PUBLIC, "<init>", "(I)V")]);
    let no_arg = signature(owner, PUBLIC, OBJECT, &[], &[(PUBLIC, "<init>", "()V")]);
    let zip = archive(&[
        ("H/java.base/java/lang/StringBuilder.sig", &with_arg),
        ("I/java.base/java/lang/StringBuilder.sig", &no_arg),
    ]);
    let ty = JavaType::Object(owner.into());
    let id = LocalId(0);
    let statements = vec![
        JirStmt::Assign {
            dst: id,
            expr: JirExpr::NewObject(owner.into()),
        },
        JirStmt::Invoke {
            dst: None,
            kind: InvokeKind::Special,
            owner: owner.into(),
            name: "<init>".into(),
            desc: "(I)V".into(),
            args: vec![JirExpr::Local(id, ty.clone()), JirExpr::ConstInt(32)],
            return_type: JavaType::Void,
        },
    ];
    let method = JirMethod::new(
        "make".into(),
        MethodSignature::new(vec![], JavaType::Void, true),
        9,
        0,
        vec![JirLocal::new(id, "builder".into(), ty, false)],
        vec![JirBlock::new(
            BlockId(0),
            0,
            statements,
            JirTerminator::Return(None),
        )],
        vec![],
        false,
    );
    let mut classes = [JirClass::new(
        "demo/Test".into(),
        OBJECT.into(),
        vec![],
        None,
        1,
        vec![],
        vec![method],
    )];
    let jdk = JdkSymbols::read_archive(Cursor::new(&zip), 18).unwrap();
    assert_eq!(
        JirOptimizePass::run_with_jdk(&mut classes, &jdk).get_ctors_paired(),
        0
    );
    let jdk = JdkSymbols::read_archive(Cursor::new(&zip), 17).unwrap();
    assert_eq!(
        JirOptimizePass::run_with_jdk(&mut classes, &jdk).get_ctors_paired(),
        1
    );
    assert!(matches!(
        classes[0].get_methods()[0].get_blocks()[0].get_stmts(),
        [JirStmt::NewInstance { class_name, desc, args, .. }]
            if class_name == owner && desc == "(I)V" && args == &[JirExpr::ConstInt(32)]
    ));
}

#[test]
fn only_recovers_a_private_wrapper_with_a_unique_factory_in_the_selected_release() {
    use crate::jir::{BlockId, LocalId};
    use crate::{
        JirBlock, JirCmp, JirExpr as E, JirLocal, JirMethod, JirOptimizePass, JirStmt as S,
        JirTerminator as T, MethodSignature,
    };

    let flags = PUBLIC | Flags::ABSTRACT | Flags::INTERFACE;
    let open = (PUBLIC, "open", "()Lp/Cursor;");
    let source = signature("p/Source", flags, OBJECT, &[], &[open]);
    let ambiguous = signature(
        "p/Source",
        flags,
        OBJECT,
        &[],
        &[open, (PUBLIC, "alternate", "()Lp/Cursor;")],
    );
    let cursor = signature(
        "p/Cursor",
        flags,
        OBJECT,
        &[],
        &[(PUBLIC, "advance", "()V")],
    );
    let wrapper = signature("p/Hidden", Flags::empty(), OBJECT, &["p/Cursor"], &[]);
    let data = archive(&[
        ("H/p/Source.sig", &source),
        ("I/p/Source.sig", &ambiguous),
        ("HI/p/Cursor.sig", &cursor),
        ("HI/p/Hidden.sig", &wrapper),
    ]);
    let jdk = JdkSymbols::read_archive(Cursor::new(&data), 17).unwrap();
    let newer = JdkSymbols::read_archive(Cursor::new(&data), 18).unwrap();
    let local = |id, owner: &str| E::Local(LocalId(id), JavaType::Object(owner.into()));
    let receiver = local(0, "p/Source");
    let instance = local(1, "p/Hidden");
    let temp = local(2, OBJECT);
    let field = |object: &E, name: &str| E::LoadField {
        object: Box::new(object.clone()),
        owner: object.get_type().get_internal_name(),
        name: name.into(),
        desc: "Ljava/lang/Object;".into(),
        java_type: temp.get_type(),
    };
    let store = |name: &str, value| S::StoreField {
        object: instance.clone(),
        owner: "p/Hidden".into(),
        name: name.into(),
        desc: "Ljava/lang/Object;".into(),
        value,
    };
    let guard = |lhs, rhs, next| T::CondBranch {
        lhs,
        rhs,
        cmp: JirCmp::Eq,
        true_target: BlockId(5),
        false_target: BlockId(next),
    };
    let block = |id, stmts, term| JirBlock::new(BlockId(id), 0, stmts, term);
    let locals = [&receiver, &instance, &temp]
        .iter()
        .enumerate()
        .map(|(i, e)| JirLocal::new(LocalId(i as u32), format!("v{i}"), e.get_type(), i == 0))
        .collect();
    let init = vec![
        S::Assign {
            dst: LocalId(1),
            expr: E::NewObject("p/Hidden".into()),
        },
        store("f_0x10", E::ConstNull),
        store("f_0x20", receiver.clone()),
    ];
    let mut method = JirMethod::new(
        "useCursor".into(),
        MethodSignature::new(vec![receiver.get_type()], JavaType::Void, true),
        0x0009,
        0,
        locals,
        vec![
            block(
                0,
                vec![],
                guard(field(&receiver, "f_0x18"), E::ConstNull, 1),
            ),
            block(1, init.clone(), T::Goto(BlockId(2))),
            block(
                2,
                vec![S::Assign {
                    dst: LocalId(2),
                    expr: field(&instance, "f_0x10"),
                }],
                guard(temp.clone(), E::ConstNull, 3),
            ),
            block(
                3,
                vec![],
                guard(
                    E::InstanceOf {
                        expr: Box::new(temp),
                        class_name: "p/Cursor".into(),
                    },
                    E::ConstInt(0),
                    4,
                ),
            ),
            block(
                4,
                vec![S::Invoke {
                    dst: None,
                    kind: InvokeKind::Interface,
                    owner: "p/Cursor".into(),
                    name: "advance".into(),
                    desc: "()V".into(),
                    args: vec![instance.clone()],
                    return_type: JavaType::Void,
                }],
                T::Return(None),
            ),
            block(
                5,
                vec![],
                T::ThrowNew {
                    exception_class: "java/lang/NullPointerException".into(),
                    message: None,
                },
            ),
        ],
        vec![],
        false,
    );
    JirOptimizePass::recover_wrapper_factories(&mut method, &newer);
    assert_eq!(method.get_blocks()[1].get_stmts(), init);
    let mut escaping = method.clone();
    escaping.get_blocks_mut()[4].set_terminator(T::Return(Some(instance)));
    JirOptimizePass::recover_wrapper_factories(&mut escaping, &jdk);
    assert_eq!(escaping.get_blocks()[1].get_stmts(), init);
    JirOptimizePass::recover_wrapper_factories(&mut method, &jdk);
    assert!(matches!(method.get_blocks()[1].get_stmts(), [S::Invoke {
        kind: InvokeKind::Interface, owner, name, desc, args, ..
    }] if owner == "p/Source" && name == "open" && desc == "()Lp/Cursor;" && args == &[receiver]));
    assert_eq!(
        method.get_locals()[1].get_java_type(),
        &JavaType::Object("p/Cursor".into())
    );
    assert!(matches!(method.get_blocks()[2].get_stmts(), [S::Assign {
        expr: E::Local(LocalId(1), JavaType::Object(class)), ..
    }] if class == "p/Cursor"));
}

#[test]
fn rejects_unusable_archives_and_identifies_malformed_entries() {
    for data in [b"invalid".to_vec(), archive(&[("H/system-modules", b"")])] {
        assert!(JdkSymbols::read_archive(Cursor::new(data), 17).is_err());
    }
    let invalid = signature("p/Broken", PUBLIC, OBJECT, &[], &[(PUBLIC, "bad", "(I)")]);
    for bytes in [b"truncated".as_slice(), &invalid] {
        let name = "H/mod/p/Broken.sig";
        let data = archive(&[(name, bytes)]);
        let err = JdkSymbols::read_archive(Cursor::new(data), 17)
            .err()
            .unwrap();
        assert!(err.contains(name), "{err}");
    }
    let class = signature("p/Api", PUBLIC, OBJECT, &[], &[]);
    let conflicting = archive(&[("89/p/Api.sig", &class), ("9/p/Api.sig", &class)]);
    assert!(JdkSymbols::read_archive(Cursor::new(&conflicting), 8).is_ok());
    let error = JdkSymbols::read_archive(Cursor::new(&conflicting), 9)
        .err()
        .unwrap();
    assert!(error.contains("duplicate signature for p/Api"), "{error}");
}

#[test]
fn reads_real_jdk_signatures_when_installed() {
    let Some(path) = find_ct_sym() else { return };
    let jdk = JdkSymbols::from_ct_sym(&path, u16::MAX).unwrap();
    assert!(jdk.has_public_constructor("java/io/ObjectOutputStream"));
    assert!(!jdk.has_public_constructor("javax/swing/JScrollPane$ScrollBar"));
    assert!(jdk.has_public_method("java/util/Map$Entry", "getKey"));
    assert!(jdk.has_public_method("javax.swing.ToolTipManager", "sharedInstance"));
    assert!(jdk.has_multiple_overloads("java/lang/String", "valueOf"));
    let substring = jdk
        .resolve_public_call(
            "java/lang/StringBuilder",
            "substring",
            &[],
            &[],
            Some(2),
            None,
            Some(true),
        )
        .unwrap();
    assert_eq!(substring.get_owner(), "java/lang/StringBuilder");
    assert_eq!(substring.get_descriptor(), "(I)Ljava/lang/String;");
    assert_eq!(
        jdk.has_public_method("java/util/List", "getFirst"),
        jdk.release() >= 21
    );
    if jdk.release() >= 21 {
        let older = JdkSymbols::from_ct_sym(&path, 17).unwrap();
        assert!(older.release() <= 17);
        assert!(!older.has_public_method("java/util/List", "getFirst"));
        assert!(jdk.has_public_method("java/util/List", "getFirst"));
    }
    assert_eq!(
        jdk.resolve_override_signature(
            &["java/awt/event/ActionListener".into()],
            "actionPerformed",
            1,
            false
        ),
        Some((
            vec![JavaType::Object("java/awt/event/ActionEvent".into())],
            JavaType::Void
        ))
    );
    assert!(
        jdk.resolve_override_signature(&[], "equals", 1, true)
            .is_some()
    );
    assert!(
        jdk.resolve_override_signature(&[], "getClass", 0, true)
            .is_none()
    );
}

mod allocations;
