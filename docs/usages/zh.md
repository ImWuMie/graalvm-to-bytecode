# g2b 使用手册

[英文版](en.md) · [项目概览](../readme/zh.md) · [命令](#commands) · [JDK](#jdk) · [类过滤](#filters) · [外部符号](#symbols) · [报告](#reports) · [验证](#verification) · [常见问题](#troubleshooting) · [测试](#tests) · [Rust API](#rust-api)

## 准备工作

在项目根目录打开 PowerShell。把 `$image` 改为待分析的 Windows x64 Native Image 文件路径，将示例中的 `example.Main` 换成 `inspect` 列出的类名。示例将 JAR 和报告写入 `target\example`，不会修改输入文件。

```powershell
cargo build --release --locked --bin g2b
if ($LASTEXITCODE -ne 0) { throw 'Build failed' }

$g2b = '.\target\release\g2b.exe'
$image = '.\app.exe'
$out = '.\target\example'
New-Item -ItemType Directory -Path $out -Force | Out-Null
$jar = Join-Path $out 'app-21.jar'
$report = Join-Path $out 'app-21.json'

& $g2b --version
& $g2b --help
& $g2b lift --help
```

首次使用建议按 `inspect` → `lift` → `verify` 的顺序操作。查看方法用 `dump-ir`，查询镜像堆中的类元数据用 `dump-heap`。这些命令都不会启动目标程序。

<a name="commands"></a>

## 命令参考

| 命令 | 必需参数 | 可选参数 |
| --- | --- | --- |
| `inspect` | `<INPUT>` | `--include`, `--exclude` |
| `lift` | `<INPUT>`, `-o <OUTPUT>` 或 `--output <OUTPUT>` | `--target-java`, `--ct-sym`, `--include`, `--exclude`, `--symbols`, `--strict`, `--report` |
| `dump-ir` | `<INPUT>`, `--method <METHOD>` | `--target-java`, `--ct-sym`, `--symbols` |
| `dump-heap` | `<INPUT>`, `--class <CLASS>` | — |
| `verify` | `<JAR>` | — |

所有子命令都支持 `-h` 和 `--help`。`<INPUT>` 指原生 PE 文件，`<JAR>` 指已生成的 JAR。

### `inspect` · 检查镜像

```powershell
& $g2b inspect $image
& $g2b inspect $image --include 'example.'
```

`Profile` 和 `JDK Major` 描述输入布局。`DynamicHubs` 和 `Compiled Methods` 是镜像级计数。`Exported Classes` 列出匹配的非原始类型类名。`Main-Class` 为 `None` 时，需另行确认可调用的入口。

### `lift` · 生成 JAR

```powershell
& $g2b lift $image -o $jar --target-java 21 --report $report
if ($LASTEXITCODE -ne 0) { throw 'Lift failed' }
& $g2b verify $jar
```

省略 `--target-java` 时，工具采用输入布局对应的 JDK 版本。当前内置布局默认生成 Java 25 类文件。`--report` 在 JAR 写入成功后生成 JSON。已有同名输出会被覆盖，请为输入、JAR 和报告使用不同路径。

```powershell
& $g2b lift $image --output "$out\app-25.jar" --report "$out\app-25.json"
& $g2b lift $image --output "$out\strict.jar" --target-java 21 --strict
```

默认模式会尽量继续处理，并记录无法映射的调用等问题。`--strict` 会在遇到不支持的指令、无法解析的调用、未映射的运行时或 JDK 调用、无法恢复的构造器参数时返回错误。严格模式中途失败时，不会生成本次的成功报告。排查时可先用默认模式加 `--report` 收集诊断。

### `dump-ir` · 对照反汇编与 JIR

```powershell
& $g2b dump-ir $image --method 'example.Main.run' --target-java 21 |
    Set-Content -Encoding utf8 "$out\method.txt"
Select-String -Path "$out\method.txt" -Pattern '^=== ', 'CATCH B', 'LOOP header='
```

`--method` 对完整方法名做区分大小写的子串匹配，可以同时匹配多个重载。`DISASM` 段显示原生地址和指令。`JIR` 段显示 JVM 描述符、局部变量、异常边、循环、基本块及终结指令。该命令使用默认应用类过滤器，仍会提升整个选定模块。没有匹配项时输出可能为空。

### `dump-heap` · 查询类元数据

```powershell
& $g2b dump-heap $image --class 'example.Main' |
    Set-Content -Encoding utf8 "$out\heap.json"
Get-Content "$out\heap.json" -Raw | ConvertFrom-Json
```

`--class` 按区分大小写的子串匹配类名。结果为 JSON 数组，无匹配项时为 `[]`。每项包含类名、父类、源文件、虚表长度和修饰符。`static_prim_bytes` 与 `static_obj_slots` 是整个镜像的静态存储统计，每项都会带上这两个值。

### `verify` · 静态检查

```powershell
& $g2b verify $jar
```

工具读取 JAR 中的 `.class`，检查文件头、常量池结构和各区段的长度边界，输出类数、方法数与主版本。它不会启动 JVM、解析所有成员引用或比较程序行为。更多检查见[验证](#verification)。

<a name="jdk"></a>

## JDK 与 ct.sym

只有 `lift` 与 `dump-ir` 需要签名归档。查找顺序如下表。显式路径必须指向文件。命令行或环境变量指定的文件无法读取时，工具会报错。

| 顺序 | 来源 | 说明 |
| --- | --- | --- |
| 1 | `--ct-sym <FILE>` | 仅本次命令 |
| 2 | `G2B_CT_SYM` | 当前进程的归档路径 |
| 3 | `JAVA_HOME` | 检查 `lib\ct.sym` |
| 4 | `PATH` | 按目录顺序查找 `javac` 或 `java` 所属的 JDK |

```powershell
$jdk = 'C:\Java\jdk-25'
$ct = Join-Path $jdk 'lib\ct.sym'
if (!(Test-Path -LiteralPath $ct -PathType Leaf)) { throw 'Check the JDK path' }
& $g2b lift $image -o $jar --target-java 21 --ct-sym $ct --report $report

$env:G2B_CT_SYM = $ct
& $g2b dump-ir $image --method 'example.Main.run' --target-java 21
```

工具从 `.sig` 读取目标版本的类层次、方法和构造器签名，包括多个版本共享的条目。若没有精确版本，工具会在标准错误流中提示，并选择不高于目标版本的最新可用签名，输出的 classfile 版本保持不变。没有可用版本时提升失败。

独立的 `ct.sym` 也可以使用。若同一 JDK 含 `jmods`，工具还会读取工厂方法中的分配指令，帮助区分返回类型相同的候选方法。输出中可能出现 `__g2b_rt.impl` 下的实现类、`__g2b_rt.ctor` 下的构造器转发子类以及运行时辅助类。

<a name="filters"></a>

## 类过滤

`inspect` 和 `lift` 使用相同的前缀规则。前缀区分大小写，用点分隔包名。可以重复传入同一选项。为避免匹配 `example2`，请使用 `example.`。

```powershell
& $g2b inspect $image --include 'example.' --include 'org.demo.'
& $g2b inspect $image --exclude 'example.internal.' --exclude 'other.'
& $g2b lift $image -o "$out\subset.jar" --include 'example.' --target-java 21
```

| 选项 | 规则 |
| --- | --- |
| 无 | 使用[默认应用类过滤器](../../crates/g2b-ir/src/lifter.rs)，排除常见 JDK、SVM 和平台包。 |
| `--include` | 只保留匹配任意包含前缀的类。 |
| `--exclude` | 自定义排除列表会替换默认列表，可能引入大量平台类。 |
| 两者同时指定 | 包含列表优先，排除列表不参与匹配。 |

过滤可能遗漏入口类或依赖。建议先用 `inspect` 检查选择范围。生成 JAR 时还可能补入辅助类。

<a name="symbols"></a>

## 外部符号

`--symbols` 接受 UTF-8 JSON。使用完整虚拟地址（VA）。以下两种写法表示同一个地址，任选一种保存为 `symbols.json`。

**地址映射** — 键按十六进制解析，可以省略 `0x`。

```json
{
  "0x140001000": "example.Helper.run"
}
```

**条目数组** — `address` 是十进制整数，`size` 可省略。

```json
[
  { "address": 5368713216, "name": "example.Helper.run", "size": 64 }
]
```

```powershell
& $g2b dump-ir $image --method 'example.Main' --symbols .\symbols.json
& $g2b lift $image -o "$out\checked.jar" --symbols .\symbols.json
```

`dump-ir` 优先使用镜像中的方法信息。对尚未解析的分支目标，工具按地址精确匹配外部符号并写入注释。`lift` 会检查符号文件能否解析，生成的类名、方法名和调用解析仍来自镜像及 JDK 签名。

<a name="reports"></a>

## 报告和性能

```powershell
$result = Get-Content -LiteralPath $report -Raw -Encoding utf8 | ConvertFrom-Json
$result | Select-Object main_class, class_count, method_count, classfile_major_version
$result.diagnostics | Group-Object severity | Select-Object Name, Count
$result.diagnostics | Select-Object -First 5 method, va, message
```

| 字段 | 说明 |
| --- | --- |
| `profile_name`, `main_class` | 镜像布局和推断的入口类，入口可能为 `null`。 |
| `class_count`, `method_count`, `classfile_major_version` | 输出 JAR 中的类数、方法数和类文件主版本。 |
| `block_count`, `loop_count`, `switch_count` | JIR 中的基本块、循环和分派指令数。 |
| `resource_count`, `lambda_indy_count`, `needs_jdk_bridge` | 资源数量、JIR 中的动态 Lambda 调用点数，以及是否需要内置桥接类。 |
| `diagnostics[]` | 每项含 `severity`、`method`、`va` 和 `message`。JSON 中的地址为十进制，终端显示十六进制。 |

设置 `G2B_PROFILE` 后，工具将计时写入标准错误流。使用以下命令可以把计时和标准输出分开保存，结束后恢复之前的环境变量。

```powershell
$previousProfile = $env:G2B_PROFILE
try {
    $env:G2B_PROFILE = '1'
    & $g2b lift $image -o "$out\profile.jar" > "$out\lift.log" 2> "$out\timing.log"
} finally {
    $env:G2B_PROFILE = $previousProfile
}
```

<a name="verification"></a>

## 验证

按需要选择检查层次。下列命令使用[前面设置的 JDK](#jdk)。两个 Java 检查器使用 JDK 24 起提供的类文件 API，所用 JDK 还须支持输入字节码版本。检查 Java 25 输出时可直接使用 JDK 25。

```powershell
$java = Join-Path $jdk 'bin\java.exe'
& $g2b verify $jar
& "$jdk\bin\javap.exe" -classpath $jar -c -p example.Main
& $java tests\CheckLayout.java $jar
& $java tests\CheckLayout.java $jar example.Main.run
& $java -Xverify:all tests\CheckConstructors.java $jar
```

- [`CheckLayout.java`](../../tests/CheckLayout.java) 直接读取 `Code` 属性。省略方法名时统计全包，指定完整的 `包名.类名.方法名` 时统计所有同名重载。`IF_GOTO` 统计条件跳转后紧接 `goto` 的次数。`CROSSINGS` 统计满足 `a < c < b < d` 的前向跳转对 `a → b` 与 `c → d`，排除 `switch` 分发表和异常边。`EH` 为异常表项数。
- [`CheckConstructors.java`](../../tests/CheckConstructors.java) 检查 `new` 和 `<init>` 的目标、签名与可访问性。它加载类时关闭初始化，不调用应用入口。`FAILED_CTORS` 或 `FAILED_NEW_TYPES` 非零时返回失败。这个检查使用运行检查器的 JDK 所提供的类。

**仅对可信的测试程序执行下一条命令。** 它会运行 JAR 的入口，需要有效的 `Main-Class` 和匹配的运行时。对照原程序的标准输出、退出码及预期副作用，才能检验具体输入上的行为。

```powershell
& $java -Xverify:all -jar $jar
```

<a name="troubleshooting"></a>

## 常见问题

| 现象 | 处理办法 |
| --- | --- |
| `invalid PE64 file` 或 `svm error` | 核对文件类型、架构和[输入布局](../readme/zh.md#支持范围)。普通 EXE、其他平台或不同 GC 的布局可能无法解析。 |
| `JDK lib/ct.sym not found` | 指定 `--ct-sym`，检查 `G2B_CT_SYM` 是否仍指向旧文件。 |
| `no class signatures` 或版本回退 | 换用含目标版本 `.sig` 的归档。仅有对应版本目录并不足以提供类签名。 |
| `strict lifting failure` | 去掉 `--strict` 收集报告，找到第一个出错的方法和地址，再用 `dump-ir` 查看。 |
| `dump-ir` 为空 | 核对大小写，先试较短的类名或方法名。检查默认过滤器是否排除了该类。 |
| `UnsupportedClassVersionError` | 检查输出主版本和实际执行的 `java -version`。需要 Java 21 时用 `--target-java 21` 重新生成。 |
| `verify` 通过但运行报错 | 检查入口、缺失依赖、构造器引用和提升诊断。JVM 可能在首次使用时才解析引用。 |

<a name="tests"></a>

## 测试配置

**基础检查**

```powershell
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
```

**JVM 集成测试**

将 `$jdk` 和 `$ct` 设置为[前面的 JDK 25 路径](#jdk)。`G2B_TEST_JAVA` 与 `G2B_TEST_JAVA21` 都是可执行文件路径。后者用于额外的 Java 21 检查，只有安装了对应 JDK 才需要设置。

```powershell
$env:G2B_CT_SYM = $ct
$env:G2B_TEST_JAVA = Join-Path $jdk 'bin\java.exe'
$env:G2B_TEST_JAVA21 = 'C:\Java\jdk-21\bin\java.exe'
cargo test --locked -p g2b-pipeline --test ct_sym --test bytecode_layout --test standard_streams
cargo test --workspace --locked
```

[标准流测试](../../crates/g2b-pipeline/tests/standard_streams.rs)生成一个小型 JAR，检查重定向前保存的引用、切换后的输出目标以及恢复后的输出。该测试需要 `G2B_CT_SYM` 和 `G2B_TEST_JAVA`，无需原生样本。

**原生程序差异测试**

[基准目录](../../tests/fixtures) 包含 Java 源文件。差异测试需要提前用匹配的 GraalVM 布局构建对应的 PE64 文件。测试会执行原生程序和生成的 JAR，比较不同输入下的标准输出及退出码。只为自己构建且信任的基准程序设置下列变量。

| 环境变量 | 基准程序 | 覆盖范围 |
| --- | --- | --- |
| `G2B_TEST_PE` | [BenchM1](../../tests/fixtures/BenchM1.java) | 整数、数组、循环 |
| `G2B_TEST_PE_M2` | [BenchM2Oop](../../tests/fixtures/BenchM2Oop.java) | 继承、异常、浮点 |
| `G2B_TEST_PE_M3` | [BenchM3Lambda](../../tests/fixtures/BenchM3Lambda.java) | Lambda 与位运算 |
| `G2B_TEST_PE_M4` | [BenchM4Jdk](../../tests/fixtures/BenchM4Jdk.java) | JDK 调用和集合 |

```powershell
$env:G2B_TEST_PE = 'C:\bench\bench_m1.exe'
$env:G2B_TEST_PE_M2 = 'C:\bench\bench_m2.exe'
$env:G2B_TEST_PE_M3 = 'C:\bench\bench_m3.exe'
$env:G2B_TEST_PE_M4 = 'C:\bench\bench_m4.exe'
cargo test --locked -p g2b-pipeline --test e2e_differential
```

未设置某个基准程序路径时，对应用例会提前返回，Cargo 仍会显示通过。可只配置已有的基准。详情见[测试实现](../../crates/g2b-pipeline/tests/e2e_differential.rs)。

<a name="rust-api"></a>

## 在 Rust 中使用

在依赖 `g2b-ir` 与 `g2b-pipeline` 的 Rust 项目中，可以通过 `LiftOptions` 为一次提升选择目标和签名归档。以下示例从 `G2B_CT_SYM` 获取路径。若要使用自动查找，可省略 `with_ct_sym` 与读取环境变量的代码。

```rust
use g2b_ir::{ClassFilter, LiftOptions};
use g2b_pipeline::LiftPipeline;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let archive = std::env::var("G2B_CT_SYM")?;
    let options =
        LiftOptions::new(ClassFilter::default_app_filter(), false, Some(21)).with_ct_sym(archive);
    let report = LiftPipeline::lift_to_jar("app.exe", "app-21.jar", &options)?;
    println!(
        "{} classes, {} diagnostics",
        report.get_class_count(),
        report.get_diagnostics().len()
    );
    LiftPipeline::verify_jar("app-21.jar")?;
    Ok(())
}
```

只需要中间表示时，调用 `LiftPipeline::lift_to_ir`。如需单独查询 JDK 签名，可用 `JdkSymbols::from_ct_sym(path, 21)?` 创建索引，`release()` 返回实际加载的版本。
