use std::collections::HashMap;

use g2b_ir::jir::{BlockId, LocalId};
use g2b_ir::{
    FieldPrimEvidence, FieldResolvePass, FieldSkeleton, FieldSpec, InvokeKind, JavaType, JirBlock,
    JirClass, JirExpr, JirLocal, JirMethod, JirOptimizePass, JirStmt, JirTerminator,
    MethodSignature,
};

#[test]
fn hoists_inherited_ref_field_and_solves_lca_and_elides_cast() {
    let obj_ty = JavaType::Object("java/lang/Object".into());
    let str_ty = JavaType::Object("java/lang/String".into());
    let base_ty = JavaType::Object("demo/Base".into());
    let sub_ty = JavaType::Object("demo/Sub".into());

    let m_set = JirMethod::new(
        "setName".into(),
        MethodSignature::new(vec![str_ty.clone()], JavaType::Void, false),
        0x0001,
        0x1000,
        vec![
            JirLocal::new(LocalId(0), "this".into(), sub_ty.clone(), true),
            JirLocal::new(LocalId(1), "s".into(), str_ty.clone(), true),
        ],
        vec![JirBlock::new(
            BlockId(0),
            0x1000,
            vec![JirStmt::StoreField {
                object: JirExpr::Local(LocalId(0), sub_ty.clone()),
                owner: "demo/Sub".into(),
                name: "f_0x4".into(),
                desc: "Ljava/lang/Object;".into(),
                value: JirExpr::Local(LocalId(1), str_ty.clone()),
            }],
            JirTerminator::Return(None),
        )],
        Vec::new(),
        false,
    );

    let m_len = JirMethod::new(
        "nameLen".into(),
        MethodSignature::new(Vec::new(), JavaType::Int, false),
        0x0001,
        0x1100,
        vec![
            JirLocal::new(LocalId(0), "this".into(), base_ty.clone(), true),
            JirLocal::new(LocalId(1), "raw".into(), obj_ty.clone(), false),
            JirLocal::new(LocalId(2), "casted".into(), str_ty.clone(), false),
            JirLocal::new(LocalId(3), "n".into(), JavaType::Int, false),
        ],
        vec![JirBlock::new(
            BlockId(0),
            0x1100,
            vec![
                JirStmt::Assign {
                    dst: LocalId(1),
                    expr: JirExpr::LoadField {
                        object: Box::new(JirExpr::Local(LocalId(0), base_ty.clone())),
                        owner: "demo/Base".into(),
                        name: "f_0x4".into(),
                        desc: "Ljava/lang/Object;".into(),
                        java_type: obj_ty.clone(),
                    },
                },
                JirStmt::Assign {
                    dst: LocalId(2),
                    expr: JirExpr::CheckCast {
                        expr: Box::new(JirExpr::Local(LocalId(1), obj_ty.clone())),
                        class_name: "java/lang/String".into(),
                        java_type: str_ty.clone(),
                    },
                },
                JirStmt::Invoke {
                    dst: Some(LocalId(3)),
                    kind: InvokeKind::Virtual,
                    owner: "java/lang/String".into(),
                    name: "length".into(),
                    desc: "()I".into(),
                    args: vec![JirExpr::Local(LocalId(2), str_ty.clone())],
                    return_type: JavaType::Int,
                },
            ],
            JirTerminator::Return(Some(JirExpr::Local(LocalId(3), JavaType::Int))),
        )],
        Vec::new(),
        false,
    );

    let base_cls = JirClass::new(
        "demo/Base".into(),
        "java/lang/Object".into(),
        Vec::new(),
        None,
        0x0021,
        vec![FieldSpec::new(
            "f_0x4".into(),
            obj_ty.clone(),
            false,
            0x0001,
            4,
            None,
        )],
        vec![m_len],
    );
    let sub_cls = JirClass::new(
        "demo/Sub".into(),
        "demo/Base".into(),
        Vec::new(),
        None,
        0x0021,
        vec![FieldSpec::new(
            "f_0x4".into(),
            obj_ty.clone(),
            false,
            0x0001,
            4,
            None,
        )],
        vec![m_set],
    );

    let mut classes = vec![base_cls, sub_cls];
    let mut skeleton = FieldSkeleton::from_classes(&classes);
    skeleton.register_synthetic_ref_map("demo/Base", &[4]);
    skeleton.register_synthetic_ref_map("demo/Sub", &[4]);

    let stats = FieldResolvePass::run(&mut classes, None, &skeleton, &HashMap::new());
    assert_eq!(stats.get_fields_hoisted_to_super(), 1);
    assert_eq!(stats.get_ref_fields_refined(), 1);
    assert_eq!(classes[0].get_fields().len(), 1);
    assert_eq!(classes[0].get_fields()[0].get_java_type(), &str_ty);
    assert!(classes[1].get_fields().is_empty());

    let sub_store = &classes[1].get_methods()[0].get_blocks()[0].get_stmts()[0];
    assert!(matches!(
        sub_store,
        JirStmt::StoreField { owner, desc, .. } if owner == "demo/Base" && desc == "Ljava/lang/String;"
    ));

    let opt_stats = JirOptimizePass::run(&mut classes);
    assert!(opt_stats.get_casts_elided() >= 1);
}

#[test]
fn solves_lca_for_subclass_hierarchy_and_widens_disjoint_types() {
    let obj_ty = JavaType::Object("java/lang/Object".into());
    let animal_ty = JavaType::Object("demo/Animal".into());
    let dog_ty = JavaType::Object("demo/Dog".into());
    let cat_ty = JavaType::Object("demo/Cat".into());
    let holder_ty = JavaType::Object("demo/Holder".into());

    let m = JirMethod::new(
        "store".into(),
        MethodSignature::new(vec![dog_ty.clone(), cat_ty.clone()], JavaType::Void, false),
        0x0001,
        0x2000,
        vec![
            JirLocal::new(LocalId(0), "this".into(), holder_ty.clone(), true),
            JirLocal::new(LocalId(1), "d".into(), dog_ty.clone(), true),
            JirLocal::new(LocalId(2), "c".into(), cat_ty.clone(), true),
        ],
        vec![JirBlock::new(
            BlockId(0),
            0x2000,
            vec![
                JirStmt::StoreField {
                    object: JirExpr::Local(LocalId(0), holder_ty.clone()),
                    owner: "demo/Holder".into(),
                    name: "f_0x4".into(),
                    desc: "Ljava/lang/Object;".into(),
                    value: JirExpr::Local(LocalId(1), dog_ty.clone()),
                },
                JirStmt::StoreField {
                    object: JirExpr::Local(LocalId(0), holder_ty.clone()),
                    owner: "demo/Holder".into(),
                    name: "f_0x4".into(),
                    desc: "Ljava/lang/Object;".into(),
                    value: JirExpr::Local(LocalId(2), cat_ty.clone()),
                },
                JirStmt::StoreField {
                    object: JirExpr::Local(LocalId(0), holder_ty.clone()),
                    owner: "demo/Holder".into(),
                    name: "f_0x8".into(),
                    desc: "Ljava/lang/Object;".into(),
                    value: JirExpr::Local(LocalId(1), dog_ty.clone()),
                },
                JirStmt::StoreField {
                    object: JirExpr::Local(LocalId(0), holder_ty.clone()),
                    owner: "demo/Holder".into(),
                    name: "f_0x8".into(),
                    desc: "Ljava/lang/Object;".into(),
                    value: JirExpr::ConstString("not-an-animal".into()),
                },
            ],
            JirTerminator::Return(None),
        )],
        Vec::new(),
        false,
    );

    let mut classes = vec![
        JirClass::new(
            "demo/Animal".into(),
            "java/lang/Object".into(),
            Vec::new(),
            None,
            0x0021,
            Vec::new(),
            Vec::new(),
        ),
        JirClass::new(
            "demo/Dog".into(),
            "demo/Animal".into(),
            Vec::new(),
            None,
            0x0021,
            Vec::new(),
            Vec::new(),
        ),
        JirClass::new(
            "demo/Cat".into(),
            "demo/Animal".into(),
            Vec::new(),
            None,
            0x0021,
            Vec::new(),
            Vec::new(),
        ),
        JirClass::new(
            "demo/Holder".into(),
            "java/lang/Object".into(),
            Vec::new(),
            None,
            0x0021,
            vec![
                FieldSpec::new("f_0x4".into(), obj_ty.clone(), false, 0x0001, 4, None),
                FieldSpec::new("f_0x8".into(), obj_ty.clone(), false, 0x0001, 8, None),
            ],
            vec![m],
        ),
    ];

    let mut skeleton = FieldSkeleton::from_classes(&classes);
    skeleton.register_synthetic_ref_map("demo/Holder", &[4, 8]);

    FieldResolvePass::run(&mut classes, None, &skeleton, &HashMap::new());
    let holder_fields = classes[3].get_fields();
    assert_eq!(holder_fields[0].get_java_type(), &animal_ty);
    assert_eq!(holder_fields[1].get_java_type(), &obj_ty);
}

#[test]
fn refines_primitive_fields_to_bool_byte_char_short_float_double() {
    let mut classes = vec![JirClass::new(
        "demo/Prims".into(),
        "java/lang/Object".into(),
        Vec::new(),
        None,
        0x0021,
        vec![
            FieldSpec::new("f_0x4".into(), JavaType::Int, false, 0x0001, 4, None),
            FieldSpec::new("f_0x5".into(), JavaType::Int, false, 0x0001, 5, None),
            FieldSpec::new("f_0x6".into(), JavaType::Int, false, 0x0001, 6, None),
            FieldSpec::new("f_0x8".into(), JavaType::Int, false, 0x0001, 8, None),
            FieldSpec::new("f_0xc".into(), JavaType::Int, false, 0x0001, 12, None),
            FieldSpec::new("f_0x10".into(), JavaType::Long, false, 0x0001, 16, None),
        ],
        Vec::new(),
    )];

    let mut prim_ev: HashMap<(String, usize), FieldPrimEvidence> = HashMap::new();
    prim_ev.insert(
        ("demo/Prims".into(), 4),
        FieldPrimEvidence {
            seen_load_u8: true,
            seen_store_1: true,
            ..Default::default()
        },
    );
    prim_ev.insert(
        ("demo/Prims".into(), 5),
        FieldPrimEvidence {
            seen_load_i8: true,
            seen_store_1: true,
            ..Default::default()
        },
    );
    prim_ev.insert(
        ("demo/Prims".into(), 6),
        FieldPrimEvidence {
            seen_load_u16: true,
            seen_store_2: true,
            ..Default::default()
        },
    );
    prim_ev.insert(
        ("demo/Prims".into(), 8),
        FieldPrimEvidence {
            seen_load_i16: true,
            seen_store_2: true,
            ..Default::default()
        },
    );
    prim_ev.insert(
        ("demo/Prims".into(), 12),
        FieldPrimEvidence {
            seen_float32: true,
            ..Default::default()
        },
    );
    prim_ev.insert(
        ("demo/Prims".into(), 16),
        FieldPrimEvidence {
            seen_float64: true,
            ..Default::default()
        },
    );

    let skeleton = FieldSkeleton::from_classes(&classes);
    let stats = FieldResolvePass::run(&mut classes, None, &skeleton, &prim_ev);
    assert_eq!(stats.get_prim_fields_refined(), 6);

    let fields = classes[0].get_fields();
    assert_eq!(fields[0].get_java_type(), &JavaType::Boolean);
    assert_eq!(fields[1].get_java_type(), &JavaType::Byte);
    assert_eq!(fields[2].get_java_type(), &JavaType::Char);
    assert_eq!(fields[3].get_java_type(), &JavaType::Short);
    assert_eq!(fields[4].get_java_type(), &JavaType::Float);
    assert_eq!(fields[5].get_java_type(), &JavaType::Double);
}

#[test]
fn tracks_reaching_local_types_across_reuse_and_null_check_blocks() {
    use g2b_ir::JirCmp;

    let obj_ty = JavaType::Object("java/lang/Object".into());
    let str_ty = JavaType::Object("java/lang/String".into());
    let widget_ty = JavaType::Object("demo/Widget".into());
    let panel_ty = JavaType::Object("demo/Panel".into());

    let m = JirMethod::new(
        "init".into(),
        MethodSignature::new(Vec::new(), JavaType::Int, false),
        0x0001,
        0x3000,
        vec![
            JirLocal::new(LocalId(0), "this".into(), panel_ty.clone(), true),
            JirLocal::new(LocalId(1), "tmp".into(), obj_ty.clone(), false),
            JirLocal::new(LocalId(2), "len".into(), JavaType::Int, false),
        ],
        vec![
            JirBlock::new(
                BlockId(0),
                0x3000,
                vec![
                    JirStmt::NewInstance {
                        dst: Some(LocalId(1)),
                        class_name: "demo/Widget".into(),
                        desc: "()V".into(),
                        args: Vec::new(),
                    },
                    JirStmt::StoreField {
                        object: JirExpr::Local(LocalId(0), panel_ty.clone()),
                        owner: "demo/Panel".into(),
                        name: "f_0x4".into(),
                        desc: "Ljava/lang/Object;".into(),
                        value: JirExpr::Local(LocalId(1), obj_ty.clone()),
                    },
                    JirStmt::Assign {
                        dst: LocalId(1),
                        expr: JirExpr::LoadField {
                            object: Box::new(JirExpr::Local(LocalId(0), panel_ty.clone())),
                            owner: "demo/Panel".into(),
                            name: "f_0x8".into(),
                            desc: "Ljava/lang/Object;".into(),
                            java_type: obj_ty.clone(),
                        },
                    },
                ],
                JirTerminator::CondBranch {
                    lhs: JirExpr::Local(LocalId(1), obj_ty.clone()),
                    rhs: JirExpr::ConstNull,
                    cmp: JirCmp::Eq,
                    true_target: BlockId(2),
                    false_target: BlockId(1),
                },
            ),
            JirBlock::new(
                BlockId(1),
                0x3020,
                vec![JirStmt::Invoke {
                    dst: Some(LocalId(2)),
                    kind: InvokeKind::Virtual,
                    owner: "java/lang/String".into(),
                    name: "length".into(),
                    desc: "()I".into(),
                    args: vec![JirExpr::Local(LocalId(1), obj_ty.clone())],
                    return_type: JavaType::Int,
                }],
                JirTerminator::Return(Some(JirExpr::Local(LocalId(2), JavaType::Int))),
            ),
            JirBlock::new(
                BlockId(2),
                0x3040,
                Vec::new(),
                JirTerminator::Return(Some(JirExpr::ConstInt(0))),
            ),
        ],
        Vec::new(),
        false,
    );

    let mut classes = vec![
        JirClass::new(
            "demo/Widget".into(),
            "java/lang/Object".into(),
            Vec::new(),
            None,
            0x0021,
            Vec::new(),
            Vec::new(),
        ),
        JirClass::new(
            "demo/Panel".into(),
            "java/lang/Object".into(),
            Vec::new(),
            None,
            0x0021,
            vec![
                FieldSpec::new("f_0x4".into(), obj_ty.clone(), false, 0x0001, 4, None),
                FieldSpec::new("f_0x8".into(), obj_ty.clone(), false, 0x0001, 8, None),
            ],
            vec![m],
        ),
    ];

    let mut skeleton = FieldSkeleton::from_classes(&classes);
    skeleton.register_synthetic_ref_map("demo/Panel", &[4, 8]);

    let stats = FieldResolvePass::run(&mut classes, None, &skeleton, &HashMap::new());
    assert_eq!(stats.get_ref_fields_refined(), 2);
    let fields = classes[1].get_fields();
    assert_eq!(fields[0].get_java_type(), &widget_ty);
    assert_eq!(fields[1].get_java_type(), &str_ty);
}

#[test]
fn does_not_hoist_abstract_prim_past_direct_abstract_owner_or_ref_sibling() {
    let obj_ty = JavaType::Object("java/lang/Object".into());
    let mut classes = vec![
        JirClass::new(
            "demo/GrandParent".into(),
            "java/lang/Object".into(),
            Vec::new(),
            None,
            0x0421,
            Vec::new(),
            Vec::new(),
        ),
        JirClass::new(
            "demo/MidAbstract".into(),
            "demo/GrandParent".into(),
            Vec::new(),
            None,
            0x0421,
            Vec::new(),
            Vec::new(),
        ),
        JirClass::new(
            "demo/LeafA".into(),
            "demo/MidAbstract".into(),
            Vec::new(),
            None,
            0x0021,
            vec![FieldSpec::new(
                "f_0x180".into(),
                JavaType::Int,
                false,
                0x0001,
                0x180,
                None,
            )],
            Vec::new(),
        ),
        JirClass::new(
            "demo/LeafB".into(),
            "demo/MidAbstract".into(),
            Vec::new(),
            None,
            0x0021,
            vec![FieldSpec::new(
                "f_0x180".into(),
                JavaType::Int,
                false,
                0x0001,
                0x180,
                None,
            )],
            Vec::new(),
        ),
        JirClass::new(
            "demo/RefSibling".into(),
            "demo/GrandParent".into(),
            Vec::new(),
            None,
            0x0021,
            vec![FieldSpec::new(
                "f_0x180".into(),
                obj_ty.clone(),
                false,
                0x0001,
                0x180,
                None,
            )],
            Vec::new(),
        ),
    ];

    let mut skeleton = FieldSkeleton::from_classes(&classes);
    skeleton.register_synthetic_ref_map("demo/RefSibling", &[0x180]);

    FieldResolvePass::run(&mut classes, None, &skeleton, &HashMap::new());
    assert!(classes[0].get_fields().is_empty());
    assert_eq!(classes[1].get_fields().len(), 1);
    assert_eq!(classes[1].get_fields()[0].get_java_type(), &JavaType::Int);
    assert!(classes[2].get_fields().is_empty());
    assert!(classes[3].get_fields().is_empty());
    assert_eq!(classes[4].get_fields().len(), 1);
}

#[test]
fn clamps_jdk_super_fields_below_instance_size_to_topmost_app_class() {
    let obj_ty = JavaType::Object("java/lang/Object".into());
    let mut classes = vec![
        JirClass::new(
            "demo/BaseDialog".into(),
            "javax/swing/JFrame".into(),
            Vec::new(),
            None,
            0x0021,
            Vec::new(),
            Vec::new(),
        ),
        JirClass::new(
            "demo/ThreeButtonDialog".into(),
            "demo/BaseDialog".into(),
            Vec::new(),
            None,
            0x0421,
            vec![FieldSpec::new(
                "f_0x9c".into(),
                JavaType::Int,
                false,
                0x0001,
                0x9c,
                None,
            )],
            Vec::new(),
        ),
        JirClass::new(
            "demo/DialogAction".into(),
            "demo/ThreeButtonDialog".into(),
            Vec::new(),
            None,
            0x0421,
            vec![
                FieldSpec::new("f_0xb8".into(), obj_ty.clone(), false, 0x0001, 0xb8, None),
                FieldSpec::new("f_0x148".into(), JavaType::Int, false, 0x0001, 0x148, None),
                FieldSpec::new("f_0x160".into(), obj_ty.clone(), false, 0x0001, 0x160, None),
                FieldSpec::new("f_0x180".into(), JavaType::Int, false, 0x0001, 0x180, None),
            ],
            Vec::new(),
        ),
    ];

    let mut skeleton = FieldSkeleton::from_classes(&classes);
    skeleton.register_jdk_super_size("javax/swing/JFrame", Some("java/awt/Frame".into()), 0x160);
    skeleton.register_synthetic_ref_map("demo/DialogAction", &[0x160]);

    assert_eq!(
        skeleton.get_nearest_jdk_super_boundary("demo/DialogAction"),
        Some(("demo/BaseDialog".into(), 0x160))
    );

    FieldResolvePass::run(&mut classes, None, &skeleton, &HashMap::new());

    let base_offs: Vec<usize> = classes[0]
        .get_fields()
        .iter()
        .map(|f| f.get_svm_offset())
        .collect();
    assert_eq!(base_offs, vec![0x9c, 0xb8, 0x148]);
    assert!(classes[1].get_fields().is_empty());
    let action_offs: Vec<usize> = classes[2]
        .get_fields()
        .iter()
        .map(|f| f.get_svm_offset())
        .collect();
    assert_eq!(action_offs, vec![0x160, 0x180]);
}
