use super::*;
use crate::jir::{BlockId, LocalId};
use crate::{
    FieldSkeleton, JirBlock, JirClass, JirExpr as E, JirLocal, JirMethod, JirOptimizePass,
    JirStmt as S, JirTerminator as T, MethodSignature,
};

fn ty(name: &str) -> JavaType {
    JavaType::Object(name.into())
}

fn raw(id: u32, name: &str) -> S {
    S::Assign {
        dst: LocalId(id),
        expr: E::NewObject(name.into()),
    }
}

fn store(id: u32, class: &str, off: usize, value: E) -> S {
    S::StoreField {
        object: E::Local(LocalId(id), ty(class)),
        owner: class.into(),
        name: format!("f_0x{off:x}"),
        desc: value.get_type().get_descriptor(),
        value,
    }
}

fn lift(jdk: &JdkSymbols, locals: &[&str], blocks: Vec<JirBlock>) -> Vec<JirClass> {
    let method = JirMethod::new(
        "test".into(),
        MethodSignature::new(vec![], JavaType::Void, true),
        9,
        0,
        locals
            .iter()
            .enumerate()
            .map(|(id, name)| JirLocal::new(LocalId(id as u32), format!("v{id}"), ty(name), false))
            .collect(),
        blocks,
        vec![],
        false,
    );
    let mut classes = vec![JirClass::new(
        "test/Caller".into(),
        OBJECT.into(),
        vec![],
        None,
        1,
        vec![],
        vec![method],
    )];
    let warnings =
        JirOptimizePass::recover_allocations(&mut classes, jdk, &FieldSkeleton::default(), None);
    assert!(warnings.is_empty(), "{warnings:?}");
    classes
}

fn block(stmts: Vec<S>) -> Vec<JirBlock> {
    vec![JirBlock::new(BlockId(0), 0, stmts, T::Return(None))]
}

#[test]
fn matches_inlined_fields_in_parameter_order_and_excludes_unrelated_factories() {
    let owner = "p/Container";
    let sig = signature(
        owner,
        PUBLIC,
        OBJECT,
        &[],
        &[
            (PUBLIC, "<init>", "(Ljava/lang/String;II)V"),
            (PUBLIC, "<init>", "(Lp/Other;)V"),
            (
                PUBLIC | Flags::STATIC,
                "parse",
                "(Ljava/lang/String;)Lp/Container;",
            ),
        ],
    );
    let zip = archive(&[("H/p/Container.sig", &sig)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let stmts = vec![
        raw(0, owner),
        store(0, owner, 12, E::ConstInt(17)),
        store(0, owner, 4, E::ConstString("ok".into())),
        store(0, owner, 8, E::ConstInt(0)),
    ];
    let classes = lift(&jdk, &[owner], block(stmts));
    assert!(
        matches!(classes[0].get_methods()[0].get_blocks()[0].get_stmts(),
            [S::NewInstance{class_name,desc,args,..}]
            if class_name==owner && desc=="(Ljava/lang/String;II)V"
                && args==&[E::ConstString("ok".into()),E::ConstInt(0),E::ConstInt(17)])
    );
}

#[test]
fn protected_initialization_is_only_emitted_on_an_extensible_subclass() {
    let ctor = (Flags::PROTECTED, "<init>", "(J)V");
    let base = signature("p/Base", PUBLIC, OBJECT, &[], &[ctor]);
    let closed = signature("p/Closed", PUBLIC | Flags::FINAL, OBJECT, &[], &[ctor]);
    let abstract_class = signature(
        "p/Abstract",
        PUBLIC | Flags::ABSTRACT,
        OBJECT,
        &[],
        &[(PUBLIC, "<init>", "()V")],
    );
    let zip = archive(&[
        ("H/p/Base.sig", &base),
        ("H/p/Closed.sig", &closed),
        ("H/p/Abstract.sig", &abstract_class),
    ]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    assert!(!jdk.has_public_constructor("p/Base"));
    assert!(!jdk.requires_subclass("p/Closed"));
    assert!(jdk.allocation_constructors("p/Abstract").is_empty());
    let classes = lift(
        &jdk,
        &["p/Base"],
        block(vec![
            raw(0, "p/Base"),
            store(0, "p/Base", 8, E::ConstLong(91)),
        ]),
    );
    assert_eq!(classes.len(), 2);
    let proxy = &classes[1];
    assert_eq!(proxy.get_super_name(), "p/Base");
    assert_eq!(
        proxy.get_super_constructors().unwrap()[0].get_descriptor(),
        "(J)V"
    );
    assert!(
        matches!(classes[0].get_methods()[0].get_blocks()[0].get_stmts(),
            [S::NewInstance{class_name,desc,args,..}]
            if class_name==proxy.get_internal_name() && desc=="(J)V" && args==&[E::ConstLong(91)])
    );
}

#[test]
fn a_live_local_alone_does_not_justify_a_longer_overload() {
    let owner = "p/Item";
    let sig = signature(
        owner,
        PUBLIC,
        OBJECT,
        &[],
        &[
            (PUBLIC, "<init>", "(Ljava/lang/String;)V"),
            (PUBLIC, "<init>", "(Lp/Parent;Ljava/lang/String;)V"),
        ],
    );
    let zip = archive(&[("H/p/Item.sig", &sig)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let text = E::ConstString("value".into());
    let parent = E::Local(LocalId(0), ty("p/Parent"));
    let classes = lift(
        &jdk,
        &["p/Parent", owner, owner],
        block(vec![
            raw(0, "p/Parent"),
            raw(1, owner),
            store(1, owner, 4, text.clone()),
            raw(2, owner),
            store(2, owner, 4, text.clone()),
            store(2, owner, 8, parent.clone()),
        ]),
    );
    assert!(matches!(
        classes[0].get_methods()[0].get_blocks()[0].get_stmts(),
        [_, S::NewInstance { desc: short, args: a, .. }, S::NewInstance { desc: long, args: b, .. }]
            if short == "(Ljava/lang/String;)V" && a == std::slice::from_ref(&text)
                && long == "(Lp/Parent;Ljava/lang/String;)V" && b == &[parent, text]
    ));
}

#[test]
fn disambiguates_private_views_and_rejects_ambiguous_or_empty_factories() {
    let parent = signature(
        "p/Bag",
        PUBLIC,
        OBJECT,
        &[],
        &[
            (PUBLIC, "<init>", "()V"),
            (PUBLIC, "leftView", "()Lp/View;"),
            (PUBLIC, "rightView", "()Lp/View;"),
            (PUBLIC | Flags::STATIC, "empty", "()Lp/View;"),
        ],
    );
    let view = signature(
        "p/View",
        PUBLIC | Flags::INTERFACE | Flags::ABSTRACT,
        OBJECT,
        &[],
        &[],
    );
    let known = signature("p/Bag$RightView", Flags::empty(), OBJECT, &["p/View"], &[]);
    let unknown = signature("p/Bag$Anonymous", Flags::empty(), OBJECT, &["p/View"], &[]);
    let zip = archive(&[
        ("H/p/Bag.sig", &parent),
        ("H/p/View.sig", &view),
        ("H/p/Bag$RightView.sig", &known),
        ("H/p/Bag$Anonymous.sig", &unknown),
    ]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let owner = "p/Bag$RightView";
    let factories = jdk.allocation_factories(&[owner.into(), "p/Bag$Anonymous".into()].into());
    assert!(!factories.contains_key("p/Bag$Anonymous"));
    let classes = lift(
        &jdk,
        &["p/Bag", owner],
        block(vec![
            raw(0, "p/Bag"),
            raw(1, owner),
            store(1, owner, 4, E::Local(LocalId(0), ty("p/Bag"))),
        ]),
    );
    assert!(
        matches!(classes[0].get_methods()[0].get_blocks()[0].get_stmts(),
            [_,S::Invoke{kind:InvokeKind::Virtual,owner,name,desc,args,..}]
            if owner=="p/Bag" && name=="rightView" && desc=="()Lp/View;"
                && args==&[E::Local(LocalId(0),ty("p/Bag"))])
    );
}

#[test]
fn defers_a_single_allocation_until_a_dominating_constructor_call() {
    let owner = "p/Holder";
    let sig = signature(
        owner,
        PUBLIC,
        OBJECT,
        &[],
        &[(PUBLIC, "<init>", "(Ljava/lang/String;)V")],
    );
    let zip = archive(&[("H/p/Holder.sig", &sig)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let value = E::ConstString("late".into());
    let call = S::Invoke {
        dst: None,
        kind: InvokeKind::Special,
        owner: owner.into(),
        name: "<init>".into(),
        desc: "(Ljava/lang/String;)V".into(),
        args: vec![E::Local(LocalId(0), ty(owner)), value.clone()],
        return_type: JavaType::Void,
    };
    let classes = lift(
        &jdk,
        &[owner],
        vec![
            JirBlock::new(BlockId(0), 0, vec![raw(0, owner)], T::Goto(BlockId(1))),
            JirBlock::new(BlockId(1), 1, vec![call], T::Return(None)),
        ],
    );
    let blocks = classes[0].get_methods()[0].get_blocks();
    assert!(blocks[0].get_stmts().is_empty());
    assert!(
        matches!(blocks[1].get_stmts(),[S::NewInstance{desc,args,..}]
            if desc=="(Ljava/lang/String;)V" && args==&[value])
    );
}

#[test]
fn inlined_allocations_are_emitted_in_dependency_order() {
    let top = signature(
        "p/Top",
        PUBLIC,
        OBJECT,
        &[],
        &[(PUBLIC, "<init>", "(Lp/Middle;)V")],
    );
    let middle = signature(
        "p/Middle",
        PUBLIC,
        OBJECT,
        &[],
        &[(PUBLIC, "<init>", "(Lp/Leaf;)V")],
    );
    let leaf = signature("p/Leaf", PUBLIC, OBJECT, &[], &[(PUBLIC, "<init>", "(I)V")]);
    let zip = archive(&[
        ("H/p/Top.sig", &top),
        ("H/p/Middle.sig", &middle),
        ("H/p/Leaf.sig", &leaf),
    ]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let names = ["p/Top", "p/Middle", "p/Leaf"];
    let stmts = vec![
        raw(0, names[0]),
        raw(1, names[1]),
        raw(2, names[2]),
        store(0, names[0], 4, E::Local(LocalId(1), ty(names[1]))),
        store(1, names[1], 4, E::Local(LocalId(2), ty(names[2]))),
        store(2, names[2], 4, E::ConstInt(75)),
    ];
    let classes = lift(&jdk, &names, block(stmts));
    let order: Vec<_> = classes[0].get_methods()[0].get_blocks()[0]
        .get_stmts()
        .iter()
        .map(|s| match s {
            S::NewInstance { class_name, .. } => class_name.as_str(),
            _ => panic!("unexpected remaining statement {s:?}"),
        })
        .collect();
    assert_eq!(order, ["p/Leaf", "p/Middle", "p/Top"]);
}

#[test]
fn retains_unused_effects_and_field_mutations_after_a_call() {
    let name = "p/Meter";
    let sig = signature(name, PUBLIC, OBJECT, &[], &[(PUBLIC, "<init>", "(I)V")]);
    let zip = archive(&[("H/p/Meter.sig", &sig)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let effect = E::Invoke {
        kind: InvokeKind::Static,
        owner: "p/Calls".into(),
        name: "next".into(),
        desc: "()J".into(),
        args: vec![],
        return_type: JavaType::Long,
    };
    let observable = S::Invoke {
        dst: None,
        kind: InvokeKind::Virtual,
        owner: name.into(),
        name: "use".into(),
        desc: "()V".into(),
        args: vec![E::Local(LocalId(0), ty(name))],
        return_type: JavaType::Void,
    };
    let update = store(0, name, 4, E::ConstInt(99));
    let classes = lift(
        &jdk,
        &[name],
        block(vec![
            raw(0, name),
            store(0, name, 4, E::ConstInt(8)),
            store(0, name, 8, effect.clone()),
            observable.clone(),
            update.clone(),
        ]),
    );
    assert!(
        matches!(classes[0].get_methods()[0].get_blocks()[0].get_stmts(),
            [S::NewInstance{args,..}, S::Assign{expr,..}, call, mutation]
            if args==&[E::ConstInt(8)] && expr==&effect && call==&observable && mutation==&update)
    );
}

#[test]
fn follows_local_copies_only_until_redefinition() {
    let owner = "p/Widget";
    let sig = signature(owner, PUBLIC, OBJECT, &[], &[(PUBLIC, "<init>", "(I)V")]);
    let zip = archive(&[("H/p/Widget.sig", &sig)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let update = store(1, owner, 4, E::ConstInt(27));
    let classes = lift(
        &jdk,
        &[owner, owner],
        block(vec![
            raw(0, owner),
            S::Assign {
                dst: LocalId(1),
                expr: E::Local(LocalId(0), ty(owner)),
            },
            store(1, owner, 4, E::ConstInt(6)),
            S::Assign {
                dst: LocalId(1),
                expr: E::ConstNull,
            },
            update.clone(),
        ]),
    );
    assert!(
        matches!(classes[0].get_methods()[0].get_blocks()[0].get_stmts(),
        [S::NewInstance{args,..},_,_,last] if args==&[E::ConstInt(6)] && last==&update)
    );
}

#[test]
fn missing_arguments_are_diagnosed_without_using_a_zero_argument_factory() {
    let owner = "p/Widget";
    let sig = signature(
        owner,
        PUBLIC,
        OBJECT,
        &[],
        &[
            (PUBLIC, "<init>", "(I)V"),
            (PUBLIC | Flags::STATIC, "empty", "()Lp/Widget;"),
        ],
    );
    let zip = archive(&[("H/p/Widget.sig", &sig)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let m = JirMethod::new(
        "build".into(),
        MethodSignature::new(vec![], JavaType::Void, true),
        9,
        0,
        vec![JirLocal::new(
            LocalId(0),
            "instance".into(),
            ty(owner),
            false,
        )],
        block(vec![raw(0, owner)]),
        vec![],
        false,
    );
    let mut classes = vec![JirClass::new(
        "p/Test".into(),
        OBJECT.into(),
        vec![],
        None,
        1,
        vec![],
        vec![m],
    )];
    let issues =
        JirOptimizePass::recover_allocations(&mut classes, &jdk, &FieldSkeleton::default(), None);
    assert_eq!(issues.len(), 1);
    assert_eq!(issues[0].get_method(), "p/Test.build");
    assert!(issues[0].get_message().contains(owner));
}

#[test]
fn preserves_implementation_hubs_for_objects_and_zero_length_arrays() {
    let hidden = signature("p/Hidden", Flags::empty(), OBJECT, &["p/View"], &[]);
    let zip = archive(&[("H/p/Hidden.sig", &hidden)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let view = ty("p/View");
    assert_eq!(
        crate::ModuleLifter::new_tlab_expr("p.Hidden", &view, &jdk, None),
        E::NewObject("p/Hidden".into())
    );
    let array_type = JavaType::Array(Box::new(view.clone()));
    assert_eq!(
        crate::ModuleLifter::new_tlab_expr("[Lp.Hidden;", &array_type, &jdk, Some(E::ConstInt(0)),),
        E::NewArray {
            elem_type: view,
            length: Box::new(E::ConstInt(0))
        }
    );
}

#[test]
fn reserves_typed_captures_before_matching_a_wider_parameter() {
    let owner = "p/Pair";
    let sig = signature(
        owner,
        PUBLIC,
        OBJECT,
        &[],
        &[(PUBLIC, "<init>", "(Ljava/lang/Object;Ljava/lang/String;)V")],
    );
    let zip = archive(&[("H/p/Pair.sig", &sig)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    let string = E::ConstString("reserved".into());
    let token = E::Local(LocalId(0), ty("p/Token"));
    let classes = lift(
        &jdk,
        &["p/Token", owner],
        block(vec![
            raw(0, "p/Token"),
            raw(1, owner),
            store(1, owner, 4, string.clone()),
            store(1, owner, 8, token.clone()),
        ]),
    );
    assert!(matches!(
        classes[0].get_methods()[0].get_blocks()[0].get_stmts(),
        [_, S::NewInstance { args, .. }] if args == &[token, string]
    ));
}

#[test]
fn propagates_protected_constructors_through_application_superclasses() {
    let base = signature(
        "p/Base",
        PUBLIC,
        OBJECT,
        &[],
        &[(Flags::PROTECTED, "<init>", "(J)V")],
    );
    let zip = archive(&[("H/p/Base.sig", &base)]);
    let jdk = JdkSymbols::read_archive(Cursor::new(zip), 17).unwrap();
    // Deliberately visit the leaf before its parent.
    let mut classes: Vec<_> = [("app/Leaf", "app/Middle"), ("app/Middle", "p/Base")]
        .into_iter()
        .map(|(child, parent)| {
            JirClass::new(child.into(), parent.into(), vec![], None, 1, vec![], vec![])
        })
        .collect();
    let issues =
        JirOptimizePass::recover_allocations(&mut classes, &jdk, &FieldSkeleton::default(), None);
    assert!(issues.is_empty());
    for c in &classes {
        let sigs = c
            .get_super_constructors()
            .expect("requires a forwarding constructor");
        assert_eq!(sigs.len(), 1);
        assert_eq!(sigs[0].get_descriptor(), "(J)V");
    }
}
