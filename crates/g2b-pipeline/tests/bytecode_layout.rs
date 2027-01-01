//! Exercise the final layout on the JVM, including exceptional control flow.
use g2b_ir::jir::{BlockId, LocalId};
use g2b_ir::{
    BinaryOp, CfgSimplifyPass, InvokeKind, JavaType, JdkSymbols, JirBlock, JirClass, JirCmp,
    JirExceptionHandler, JirExpr, JirLocal, JirMethod, JirModule, JirStmt, JirTerminator,
    MethodSignature, StackifyPass,
};
use g2b_jvm::JarPackager;
use std::{env, fs, process::Command};

fn block(id: u32, stmts: Vec<JirStmt>, term: JirTerminator) -> JirBlock {
    JirBlock::new(BlockId(id), u64::from(id), stmts, term)
}
fn store(expr: JirExpr) -> JirStmt {
    JirStmt::Assign {
        dst: LocalId(2),
        expr,
    }
}
fn int(name: u32) -> JirExpr {
    JirExpr::Local(LocalId(name), JavaType::Int)
}
fn bin(op: BinaryOp, lhs: JirExpr, rhs: JirExpr) -> JirExpr {
    JirExpr::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        java_type: JavaType::Int,
    }
}
fn caught(t: u32, h: u32, name: &str) -> JirExceptionHandler {
    JirExceptionHandler::new(BlockId(t), BlockId(h), Some(format!("java/lang/{name}")))
}

fn guarded() -> JirMethod {
    // The array length read is outside both catches. The two arms share
    // a narrow catch followed by a broad one, deliberately in reverse ID order.
    let array = JavaType::from_descriptor("[I");
    let arg = JirExpr::Local(LocalId(0), array.clone());
    JirMethod::new(
        "guarded".into(),
        MethodSignature::new(vec![array.clone(), JavaType::Int], JavaType::Int, true),
        0x0009,
        0,
        vec![
            JirLocal::new(LocalId(0), "a".into(), array, true),
            JirLocal::new(LocalId(1), "key".into(), JavaType::Int, true),
            JirLocal::new(LocalId(2), "v".into(), JavaType::Int, false),
        ],
        vec![
            block(
                0,
                vec![store(JirExpr::ArrayLength(Box::new(arg.clone())))],
                JirTerminator::CondBranch {
                    lhs: int(1),
                    rhs: JirExpr::ConstInt(0),
                    cmp: JirCmp::Eq,
                    true_target: BlockId(1),
                    false_target: BlockId(2),
                },
            ),
            block(
                1,
                vec![store(JirExpr::LoadArray {
                    array: Box::new(arg),
                    index: Box::new(JirExpr::ConstInt(1)),
                    elem_type: JavaType::Int,
                })],
                JirTerminator::Goto(BlockId(3)),
            ),
            block(
                2,
                vec![store(bin(
                    BinaryOp::Div,
                    int(2),
                    bin(BinaryOp::Sub, int(1), JirExpr::ConstInt(1)),
                ))],
                JirTerminator::Goto(BlockId(3)),
            ),
            block(
                3,
                vec![],
                JirTerminator::Return(Some(bin(BinaryOp::Add, int(2), JirExpr::ConstInt(3)))),
            ),
            block(
                4,
                vec![],
                JirTerminator::Return(Some(JirExpr::ConstInt(-2))),
            ),
            block(
                5,
                vec![],
                JirTerminator::Return(Some(JirExpr::ConstInt(-1))),
            ),
        ],
        vec![
            caught(1, 5, "ArrayIndexOutOfBoundsException"),
            caught(1, 4, "RuntimeException"),
            caught(2, 5, "ArrayIndexOutOfBoundsException"),
            caught(2, 4, "RuntimeException"),
        ],
        false,
    )
}

fn mixed_entry() -> JirMethod {
    // The ordinary path must keep the exact argument supplied by the
    // caller. Only the exceptional path consumes a value from the JVM stack.
    let ty = JavaType::Object("java/lang/Throwable".into());
    JirMethod::new(
        "mixed".into(),
        MethodSignature::new(vec![ty.clone(), JavaType::Int], ty.clone(), true),
        0x0009,
        0,
        vec![
            JirLocal::new(LocalId(0), "arg".into(), ty.clone(), true),
            JirLocal::new(LocalId(1), "d".into(), JavaType::Int, true),
            JirLocal::new(LocalId(2), "result".into(), ty.clone(), false),
            JirLocal::new(LocalId(3), "q".into(), JavaType::Int, false),
        ],
        vec![
            block(
                0,
                vec![JirStmt::Assign {
                    dst: LocalId(3),
                    expr: bin(BinaryOp::Div, JirExpr::ConstInt(11), int(1)),
                }],
                JirTerminator::Goto(BlockId(1)),
            ),
            block(
                1,
                vec![store(JirExpr::Local(LocalId(0), ty.clone()))],
                JirTerminator::Goto(BlockId(2)),
            ),
            block(
                2,
                vec![],
                JirTerminator::Return(Some(JirExpr::Local(LocalId(2), ty))),
            )
            .with_exception_catch(Some(LocalId(2))),
        ],
        vec![caught(0, 2, "ArithmeticException")],
        false,
    )
}

fn guarded_writer() -> JirMethod {
    let sink = JavaType::Object("java/io/Writer".into());
    let writer = JavaType::Object("java/io/PrintWriter".into());
    let receiver = JirExpr::Local(LocalId(2), writer.clone());
    let cleanup = JirTerminator::Goto(BlockId(2));
    JirMethod::new(
        "guardedWriter".into(),
        MethodSignature::new(vec![sink.clone()], JavaType::Int, true),
        0x0009,
        0,
        vec![
            JirLocal::new(LocalId(0), "sink".into(), sink.clone(), true),
            JirLocal::new(LocalId(2), "writer".into(), writer, false),
        ],
        vec![
            block(
                0,
                vec![JirStmt::NewInstance {
                    dst: Some(LocalId(2)),
                    class_name: "java/io/PrintWriter".into(),
                    desc: "(Ljava/io/Writer;)V".into(),
                    args: vec![JirExpr::Local(LocalId(0), sink)],
                }],
                cleanup.clone(),
            ),
            block(1, vec![store(JirExpr::ConstNull)], cleanup),
            block(
                2,
                vec![],
                JirTerminator::CondBranch {
                    lhs: receiver.clone(),
                    cmp: JirCmp::Eq,
                    rhs: JirExpr::ConstNull,
                    true_target: BlockId(4),
                    false_target: BlockId(3),
                },
            ),
            block(
                3,
                vec![JirStmt::Invoke {
                    dst: None,
                    kind: InvokeKind::Virtual,
                    owner: "java/io/PrintWriter".into(),
                    name: "close".into(),
                    desc: "()V".into(),
                    args: vec![receiver],
                    return_type: JavaType::Void,
                }],
                JirTerminator::Return(Some(JirExpr::ConstInt(1))),
            ),
            block(4, vec![], JirTerminator::Return(Some(JirExpr::ConstInt(0)))),
        ],
        vec![caught(0, 1, "NullPointerException")],
        false,
    )
}

fn comparison(name: &str, ty: JavaType, true_first: bool) -> JirMethod {
    let zero = if ty == JavaType::Double {
        JirExpr::ConstDouble(0.0)
    } else {
        JirExpr::ConstFloat(0.0)
    };
    let mut blocks = vec![
        block(
            0,
            vec![],
            JirTerminator::CondBranch {
                lhs: JirExpr::Local(LocalId(0), ty.clone()),
                rhs: zero,
                cmp: JirCmp::Lt,
                true_target: BlockId(1),
                false_target: BlockId(2),
            },
        ),
        block(1, vec![], JirTerminator::Return(Some(JirExpr::ConstInt(1)))),
        block(2, vec![], JirTerminator::Return(Some(JirExpr::ConstInt(0)))),
    ];
    if !true_first {
        blocks.swap(1, 2);
    }
    JirMethod::new(
        name.into(),
        MethodSignature::new(vec![ty.clone()], JavaType::Int, true),
        0x0009,
        0,
        vec![JirLocal::new(LocalId(0), "value".into(), ty, true)],
        blocks,
        vec![],
        false,
    )
}

#[test]
fn exception_priority_coverage_and_fallthrough_work_on_the_jvm() {
    let Ok(java) = env::var("G2B_TEST_JAVA") else {
        return;
    };
    let jdk = env::var_os("G2B_CT_SYM")
        .map(|p| JdkSymbols::from_ct_sym(p, 21).unwrap())
        .unwrap_or_default();
    let mut classes = vec![JirClass::new(
        "Layout".into(),
        "java/lang/Object".into(),
        vec![],
        None,
        0x0021,
        vec![],
        vec![guarded(), mixed_entry(), guarded_writer()],
    )];
    CfgSimplifyPass::run(&mut classes);
    StackifyPass::run(&mut classes);
    CfgSimplifyPass::run_for_emission(&mut classes, &jdk);
    // Keep both physical orderings, independently of the CFG pass's choice.
    classes[0].get_methods_mut().extend([
        comparison("firstD", JavaType::Double, true),
        comparison("secondD", JavaType::Double, false),
        comparison("firstF", JavaType::Float, true),
        comparison("secondF", JavaType::Float, false),
    ]);
    let module = JirModule::new(65, None, classes, vec![], false, vec![]);
    let dir = env::temp_dir().join(format!("g2b_layout_{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let jar = dir.join("layout.jar");
    let source = dir.join("Check.java");
    JarPackager::emit_module_to_jar(&module, &jar).unwrap();
    fs::write(
        &source,
        r#"
class Check {
    public static void main(String[] args) {
        if (Layout.guarded(new int[]{5, 17}, 0) != 20) throw new AssertionError("array load");
        if (Layout.guarded(new int[9], 4) != 6) throw new AssertionError("divide");
        if (Layout.guarded(new int[0], 0) != -1) throw new AssertionError("catch order");
        if (Layout.guarded(new int[1], 1) != -2) throw new AssertionError("broad catch");
        try {
            Layout.guarded(null, 1);
            throw new AssertionError("unprotected array length");
        } catch (NullPointerException expected) {}
        for (double v : new double[]{Double.NaN, -0.0, 0.0, Double.NEGATIVE_INFINITY,
                                     Double.POSITIVE_INFINITY, -3.5, 4.5}) {
            int expected = v < 0 ? 1 : 0;
            if (Layout.firstD(v) != expected || Layout.secondD(v) != expected
                || Layout.firstF((float)v) != expected || Layout.secondF((float)v) != expected)
                throw new AssertionError("floating fallthrough " + v);
        }
        Throwable original = new Throwable();
        if (Layout.mixed(original, 3) != original) throw new AssertionError("ordinary entry");
        if (!(Layout.mixed(original, 0) instanceof ArithmeticException))
            throw new AssertionError("exception entry");
        var sink = new java.io.StringWriter() {
            int closes;
            public void close() { closes++; }
        };
        if (Layout.guardedWriter(sink) != 1 || sink.closes != 1)
            throw new AssertionError("close the initialized writer exactly once");
        if (Layout.guardedWriter(null) != 0)
            throw new AssertionError("skip close after a failed constructor");
    }
}
"#,
    )
    .unwrap();
    let result = Command::new(java)
        .args(["-Xverify:all", "-cp"])
        .arg(&jar)
        .arg(&source)
        .output()
        .unwrap();
    fs::remove_file(source).unwrap();
    fs::remove_file(jar).unwrap();
    fs::remove_dir(dir).unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
