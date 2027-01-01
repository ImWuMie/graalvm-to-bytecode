use std::{env, fs, process::Command};

use g2b_ir::jir::{BlockId, LocalId};
use g2b_ir::{
    CfgSimplifyPass, FieldSpec, InvokeKind, JavaType, JdkSymbols, JirBlock, JirClass, JirExpr,
    JirLocal, JirMethod, JirModule, JirStmt, JirTerminator, MethodSignature, StackifyPass,
    StaticInitValue, SystemStream,
};
use g2b_jvm::JarPackager;

#[test]
fn spilled_receiver_and_saved_alias_survive_standard_stream_redirection() {
    let (Some(java), Some(archive)) = (env::var_os("G2B_TEST_JAVA"), env::var_os("G2B_CT_SYM"))
    else {
        return;
    };
    let jdk = JdkSymbols::from_ct_sym(archive, 21).unwrap();
    let out = SystemStream::Out;
    let stream = out.java_type();
    let args = JavaType::from_descriptor("[Ljava/lang/String;");
    let saved = FieldSpec::new(
        "saved".into(),
        JavaType::Object("java/lang/Object".into()),
        true,
        0x0009,
        0,
        Some(StaticInitValue::SystemStream(out)),
    );
    let setter = out.setter(&jdk).unwrap();
    let redirect = |value| JirStmt::Invoke {
        dst: None,
        kind: setter.invoke_kind(),
        owner: setter.get_owner().into(),
        name: setter.get_name().into(),
        desc: setter.get_descriptor().into(),
        args: vec![value],
        return_type: JavaType::Void,
    };
    let print = |receiver, text: &str| JirStmt::Invoke {
        dst: None,
        kind: InvokeKind::Virtual,
        owner: "java/io/PrintStream".into(),
        name: "println".into(),
        desc: "(Ljava/lang/String;)V".into(),
        args: vec![receiver, JirExpr::ConstString(text.into())],
        return_type: JavaType::Void,
    };
    let body = vec![
        JirStmt::Assign {
            dst: LocalId(1),
            expr: out.load(),
        },
        redirect(SystemStream::Err.load()),
        print(JirExpr::Local(LocalId(1), stream.clone()), "captured"),
        print(out.load(), "redirected"),
        redirect(JirExpr::LoadStatic {
            owner: "Streams".into(),
            name: saved.get_name().into(),
            desc: saved.get_java_type().get_descriptor(),
            java_type: stream.clone(),
        }),
        print(out.load(), "restored"),
    ];
    let main = JirMethod::new(
        "main".into(),
        MethodSignature::new(vec![args.clone()], JavaType::Void, true),
        0x0009,
        0,
        vec![
            JirLocal::new(LocalId(0), "args".into(), args, true),
            JirLocal::new(LocalId(1), "stream".into(), stream, false),
        ],
        vec![JirBlock::new(
            BlockId(0),
            0,
            body,
            JirTerminator::Return(None),
        )],
        vec![],
        true,
    );
    let mut classes = vec![JirClass::new(
        "Streams".into(),
        "java/lang/Object".into(),
        vec![],
        None,
        0x0021,
        vec![saved],
        vec![main],
    )];
    CfgSimplifyPass::run(&mut classes);
    StackifyPass::run(&mut classes);
    CfgSimplifyPass::run_for_emission(&mut classes, &jdk);
    let module = JirModule::new(65, Some("Streams".into()), classes, vec![], false, vec![]);
    let jar = env::temp_dir().join(format!("g2b_streams_{}.jar", std::process::id()));
    JarPackager::emit_module_to_jar(&module, &jar).unwrap();
    for runtime in [Some(java), env::var_os("G2B_TEST_JAVA21")]
        .into_iter()
        .flatten()
    {
        let result = Command::new(runtime)
            .args(["-Xverify:all", "-jar"])
            .arg(&jar)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(result.status.success(), "{stderr}");
        assert_eq!(stdout.lines().collect::<Vec<_>>(), ["captured", "restored"]);
        assert_eq!(stderr.lines().collect::<Vec<_>>(), ["redirected"]);
    }
    fs::remove_file(jar).unwrap();
}
