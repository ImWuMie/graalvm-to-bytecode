use std::{env, fs, process::Command};

use g2b_ir::jir::{BlockId, LocalId};
use g2b_ir::{
    JavaType, JdkApiCatalog, JirBlock, JirClass, JirExpr, JirLocal, JirMethod, JirModule, JirStmt,
    JirTerminator, MethodSignature,
};
use g2b_jvm::JarPackager;

#[test]
fn forwarding_constructors_preserve_protected_access_and_wide_slots() {
    let Ok(java) = env::var("G2B_TEST_JAVA") else {
        return;
    };
    let subclass = |name: &str, parent: &str, descriptor: &str| {
        let mut class = JirClass::new(
            name.into(),
            parent.into(),
            vec![],
            None,
            0x0021,
            vec![],
            vec![],
        );
        let (params, result) = JdkApiCatalog::parse_method_descriptor(descriptor);
        class.set_super_constructors(vec![MethodSignature::new(params, result, false)]);
        class
    };
    let classes = vec![
        subclass(
            "WrappedInput",
            "java/io/FilterInputStream",
            "(Ljava/io/InputStream;)V",
        ),
        subclass("NestedInput", "WrappedInput", "(Ljava/io/InputStream;)V"),
        subclass(
            "TimedAction",
            "java/awt/event/ActionEvent",
            "(Ljava/lang/Object;ILjava/lang/String;JI)V",
        ),
    ];
    let module = JirModule::new(52, None, classes, vec![], false, vec![]);
    let dir = env::temp_dir().join(format!("g2b_forwarding_{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let jar = dir.join("forward.jar");
    let source = dir.join("Test.java");
    JarPackager::emit_module_to_jar(&module, &jar).unwrap();
    fs::write(
        &source,
        r#"
import java.io.ByteArrayInputStream;
class Test {
    public static void main(String[] args) throws Exception {
        WrappedInput stream = new NestedInput(new ByteArrayInputStream(new byte[]{42}));
        TimedAction action = new TimedAction(stream, 17, "test", 0x1020304050607080L, 23);
        if (stream.read() != 42 || action.getSource() != stream || action.getID() != 17
            || !"test".equals(action.getActionCommand())
            || action.getWhen() != 0x1020304050607080L || action.getModifiers() != 23)
            throw new AssertionError("Constructor arguments changed");
        for (Class<?> type : new Class<?>[]{WrappedInput.class, NestedInput.class, TimedAction.class}) {
            try {
                type.getDeclaredConstructor();
                throw new AssertionError("Unexpected default constructor");
            } catch (NoSuchMethodException expected) {}
        }
    }
}
"#,
    )
    .unwrap();
    let output = Command::new(java)
        .args(["-Xverify:all", "-Djava.awt.headless=true", "-cp"])
        .arg(&jar)
        .arg(&source)
        .output()
        .unwrap();
    fs::remove_file(source).unwrap();
    fs::remove_file(jar).unwrap();
    fs::remove_dir(dir).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn static_interface_calls_link_on_the_jvm() {
    let Ok(java) = env::var("G2B_TEST_JAVA") else {
        return;
    };

    // Both the statement and the nested expressions need an InterfaceMethodref
    // with invokestatic. The JVM checks the reference kind when linking the call.
    let resolve = |name| {
        JdkApiCatalog::resolve_public_call(
            "java.util.stream.IntStream",
            name,
            &[],
            &[],
            Some(2),
            Some(0),
            Some(false),
        )
        .unwrap()
    };
    let range = resolve("range");
    let stream = JirExpr::Invoke {
        kind: range.invoke_kind(),
        owner: range.get_owner().into(),
        name: range.get_name().into(),
        desc: range.get_descriptor().into(),
        args: vec![JirExpr::ConstInt(1), JirExpr::ConstInt(3)],
        return_type: range.get_return_type().clone(),
    };
    let concat = resolve("concat");
    let call = JirStmt::Invoke {
        dst: None,
        kind: concat.invoke_kind(),
        owner: concat.get_owner().into(),
        name: concat.get_name().into(),
        desc: concat.get_descriptor().into(),
        args: vec![stream.clone(), stream],
        return_type: concat.get_return_type().clone(),
    };
    let args = JavaType::from_descriptor("[Ljava/lang/String;");
    let main = JirMethod::new(
        "main".into(),
        MethodSignature::new(vec![args.clone()], JavaType::Void, true),
        0x0009,
        0,
        vec![JirLocal::new(LocalId(0), "args".into(), args, true)],
        vec![JirBlock::new(
            BlockId(0),
            0,
            vec![call],
            JirTerminator::Return(None),
        )],
        Vec::new(),
        true,
    );
    let class = JirClass::new(
        "Streams".into(),
        "java/lang/Object".into(),
        vec![],
        None,
        0x0021,
        vec![],
        vec![main],
    );
    let module = JirModule::new(
        52,
        Some("Streams".into()),
        vec![class],
        vec![],
        false,
        vec![],
    );
    let jar = env::temp_dir().join(format!("g2b_ct_sym_{}.jar", std::process::id()));
    JarPackager::emit_module_to_jar(&module, &jar).unwrap();
    let output = Command::new(java)
        .args(["-Xverify:all", "-jar"])
        .arg(&jar)
        .output()
        .unwrap();
    fs::remove_file(jar).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
