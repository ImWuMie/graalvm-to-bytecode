# g2b usage guide

[Chinese version](zh.md) · [Overview](../readme/en.md) · [Commands](#commands) · [JDK](#jdk) · [Filters](#filters) · [Symbols](#symbols) · [Reports](#reports) · [Verification](#verification) · [Troubleshooting](#troubleshooting) · [Tests](#tests) · [Rust API](#rust-api)

## Setup

Run the examples from the repository root in PowerShell. Set `$image` to the path of a Windows x64 Native Image and replace `example.Main` with a class name from `inspect`. The examples write JARs and reports to `target\example` and leave the input file untouched.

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

For a first run, use `inspect` → `lift` → `verify`. Use `dump-ir` to study a method or `dump-heap` to inspect class metadata in the image heap. All five commands analyze files without running the target.

<a name="commands"></a>

## Commands

| Command | Required | Optional |
| --- | --- | --- |
| `inspect` | `<INPUT>` | `--include`, `--exclude` |
| `lift` | `<INPUT>`, `-o <OUTPUT>` or `--output <OUTPUT>` | `--target-java`, `--ct-sym`, `--include`, `--exclude`, `--symbols`, `--strict`, `--report` |
| `dump-ir` | `<INPUT>`, `--method <METHOD>` | `--target-java`, `--ct-sym`, `--symbols` |
| `dump-heap` | `<INPUT>`, `--class <CLASS>` | — |
| `verify` | `<JAR>` | — |

Every subcommand accepts `-h` and `--help`. `<INPUT>` refers to the native PE file and `<JAR>` to a generated JAR.

### `inspect` · Inspect the image

```powershell
& $g2b inspect $image
& $g2b inspect $image --include 'example.'
```

`Profile` and `JDK Major` describe the input layout. `DynamicHubs` and `Compiled Methods` count entries across the image. `Exported Classes` lists matching non-primitive class names. If `Main-Class` is `None`, check which entry point is available.

### `lift` · Produce a JAR

```powershell
& $g2b lift $image -o $jar --target-java 21 --report $report
if ($LASTEXITCODE -ne 0) { throw 'Lift failed' }
& $g2b verify $jar
```

Omit `--target-java` to use the release associated with the input layout. The built-in layout defaults to Java 25 classfiles. `--report` writes JSON after the JAR is created. Existing output files are overwritten, so choose distinct paths for the input, JAR and report.

```powershell
& $g2b lift $image --output "$out\app-25.jar" --report "$out\app-25.json"
& $g2b lift $image --output "$out\strict.jar" --target-java 21 --strict
```

The default mode continues where possible and records diagnostics. `--strict` fails on unsupported instructions, unresolved call targets, unmapped runtime or JDK calls, and unrecoverable constructor arguments. A failed strict lift produces no new success report. Use the default mode with `--report` to collect diagnostics first.

### `dump-ir` · Compare disassembly and JIR

```powershell
& $g2b dump-ir $image --method 'example.Main.run' --target-java 21 |
    Set-Content -Encoding utf8 "$out\method.txt"
Select-String -Path "$out\method.txt" -Pattern '^=== ', 'CATCH B', 'LOOP header='
```

`--method` matches a case-sensitive substring of the qualified method name and can match several overloads. `DISASM` shows native addresses and instructions. `JIR` shows JVM descriptors, locals, exception edges, loops, blocks and terminators. The command uses the default application filter and still lifts the selected module. If no method matches, the command may print nothing.

### `dump-heap` · Inspect class metadata

```powershell
& $g2b dump-heap $image --class 'example.Main' |
    Set-Content -Encoding utf8 "$out\heap.json"
Get-Content "$out\heap.json" -Raw | ConvertFrom-Json
```

`--class` matches a case-sensitive substring of a class name. The result is a JSON array, or `[]` when nothing matches. Entries describe the class, superclass, source file, vtable length and modifiers. `static_prim_bytes` and `static_obj_slots` are image-wide storage totals repeated in each entry.

### `verify` · Check classfile structure

```powershell
& $g2b verify $jar
```

The checker reads `.class` entries, checks headers, constant pool structure and section bounds, then reports class and method counts and the major version. It does not start a JVM, resolve every member reference or compare program behavior. See [verification](#verification) for further checks.

<a name="jdk"></a>

## JDK and ct.sym

Only `lift` and `dump-ir` require a signature archive. The search follows the order below. Explicit paths must point to a file. An unreadable archive selected by the flag or `G2B_CT_SYM` causes an error.

| Order | Source | Behavior |
| --- | --- | --- |
| 1 | `--ct-sym <FILE>` | This invocation only |
| 2 | `G2B_CT_SYM` | Archive path from the process environment |
| 3 | `JAVA_HOME` | Check `lib\ct.sym` under the JDK home |
| 4 | `PATH` | Search PATH directories for a JDK containing `javac` or `java` |

```powershell
$jdk = 'C:\Java\jdk-25'
$ct = Join-Path $jdk 'lib\ct.sym'
if (!(Test-Path -LiteralPath $ct -PathType Leaf)) { throw 'Check the JDK path' }
& $g2b lift $image -o $jar --target-java 21 --ct-sym $ct --report $report

$env:G2B_CT_SYM = $ct
& $g2b dump-ir $image --method 'example.Main.run' --target-java 21
```

The reader loads class hierarchies, method signatures and constructors from `.sig` entries, including entries shared by releases. If an exact match is missing, it warns on stderr and selects the newest available signatures at or below the target. The classfile version stays at the requested release. Lifting fails if no release qualifies.

A standalone `ct.sym` works too. When the same JDK has `jmods`, allocation instructions in factory methods can help distinguish candidates with the same return type. The output can include implementation classes under `__g2b_rt.impl`, constructor-forwarding subclasses under `__g2b_rt.ctor` and runtime helpers.

<a name="filters"></a>

## Class filters

`inspect` and `lift` use the same case-sensitive prefixes in dotted class names. Repeat an option to supply several prefixes. Use `example.` to avoid matching `example2`.

```powershell
& $g2b inspect $image --include 'example.' --include 'org.demo.'
& $g2b inspect $image --exclude 'example.internal.' --exclude 'other.'
& $g2b lift $image -o "$out\subset.jar" --include 'example.' --target-java 21
```

| Option | Behavior |
| --- | --- |
| None | Use the [default application filter](../../crates/g2b-ir/src/lifter.rs), which excludes common JDK, SVM and platform packages. |
| `--include` | Keep classes matching any included prefix. |
| `--exclude` | The custom exclusions replace the defaults and may bring in many platform classes. |
| Both | The include list takes precedence. Exclusions are ignored. |

Filtering may omit the main class or dependencies. Preview the selection with `inspect`. The emitted JAR can include additional helper classes.

<a name="symbols"></a>

## External symbols

`--symbols` accepts UTF-8 JSON with full virtual addresses (VAs). The following two forms describe the same address. Save either one as `symbols.json`.

**Address map** — Keys are hexadecimal with an optional `0x` prefix.

```json
{
  "0x140001000": "example.Helper.run"
}
```

**Entry array** — `address` is a decimal integer and `size` is optional.

```json
[
  { "address": 5368713216, "name": "example.Helper.run", "size": 64 }
]
```

```powershell
& $g2b dump-ir $image --method 'example.Main' --symbols .\symbols.json
& $g2b lift $image -o "$out\checked.jar" --symbols .\symbols.json
```

`dump-ir` uses image method metadata first. Unresolved branch targets receive annotations on exact address matches. `lift` validates the symbol file. Class names, method names and call resolution still come from the image and JDK signatures.

<a name="reports"></a>

## Reports and timing

```powershell
$result = Get-Content -LiteralPath $report -Raw -Encoding utf8 | ConvertFrom-Json
$result | Select-Object main_class, class_count, method_count, classfile_major_version
$result.diagnostics | Group-Object severity | Select-Object Name, Count
$result.diagnostics | Select-Object -First 5 method, va, message
```

| Field | Description |
| --- | --- |
| `profile_name`, `main_class` | Layout profile and inferred main class, which may be `null`. |
| `class_count`, `method_count`, `classfile_major_version` | Class and method counts and the major version of emitted classfiles. |
| `block_count`, `loop_count`, `switch_count` | Basic blocks, loops and switch terminators in JIR. |
| `resource_count`, `lambda_indy_count`, `needs_jdk_bridge` | Resource count, dynamic lambda sites in JIR and whether the bundled bridge is needed. |
| `diagnostics[]` | Each entry contains `severity`, `method`, `va` and `message`. Addresses are decimal in JSON and hexadecimal in the console. |

Set `G2B_PROFILE` to write timings to stderr. The example keeps timing logs separate from stdout and restores the previous setting.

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

## Verification

Choose the checks that answer your question. The commands use the [JDK configured above](#jdk). Both Java helpers use the classfile API available in JDK 24 and later. The JDK must also support the input classfile version. Use JDK 25 for Java 25 output.

```powershell
$java = Join-Path $jdk 'bin\java.exe'
& $g2b verify $jar
& "$jdk\bin\javap.exe" -classpath $jar -c -p example.Main
& $java tests\CheckLayout.java $jar
& $java tests\CheckLayout.java $jar example.Main.run
& $java -Xverify:all tests\CheckConstructors.java $jar
```

- [`CheckLayout.java`](../../tests/CheckLayout.java) reads `Code` attributes directly. Pass a fully qualified `package.Class.method` to include all overloads, or omit it for the entire JAR. `IF_GOTO` counts conditional branches immediately followed by a `goto`. `CROSSINGS` counts pairs of forward jumps `a → b` and `c → d` where `a < c < b < d`, excluding switch tables and exception edges. `EH` counts exception table entries.
- [`CheckConstructors.java`](../../tests/CheckConstructors.java) checks allocation targets, constructor descriptors and access. It loads classes with initialization disabled and never calls the application entry point. It fails if `FAILED_CTORS` or `FAILED_NEW_TYPES` is nonzero. Platform classes come from the JDK running the checker.

**Run the next command only for a trusted test program.** It executes the JAR entry point and requires a valid `Main-Class` and compatible runtime. Compare stdout, exit codes and expected side effects with the original program for each test input.

```powershell
& $java -Xverify:all -jar $jar
```

<a name="troubleshooting"></a>

## Troubleshooting

| Symptom | What to check |
| --- | --- |
| `invalid PE64 file` or `svm error` | Check the file format, architecture and [input layout](../readme/en.md#scope). A regular EXE, another platform or a different GC layout may fail to parse. |
| `JDK lib/ct.sym not found` | Pass `--ct-sym` and check for a stale `G2B_CT_SYM` setting. |
| `no class signatures` or a release fallback | Select an archive containing `.sig` files for the requested release. A release directory alone may contain no class signatures. |
| `strict lifting failure` | Collect a report without `--strict`, locate the first affected method and address, then inspect it with `dump-ir`. |
| Empty `dump-ir` | Check case, try a shorter class or method name and check whether the default filter excludes the class. |
| `UnsupportedClassVersionError` | Compare the classfile major version with `java -version`. Rebuild with `--target-java 21` when targeting Java 21. |
| Runtime failure after `verify` | Check the entry point, missing dependencies, constructor references and lift diagnostics. The JVM may resolve references on first use. |

<a name="tests"></a>

## Test setup

**Baseline checks**

```powershell
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
```

**JVM integration tests**

Set `$jdk` and `$ct` using the [JDK 25 setup above](#jdk). Both `G2B_TEST_JAVA` and `G2B_TEST_JAVA21` point to executables. Set the latter for additional Java 21 checks if that JDK is installed.

```powershell
$env:G2B_CT_SYM = $ct
$env:G2B_TEST_JAVA = Join-Path $jdk 'bin\java.exe'
$env:G2B_TEST_JAVA21 = 'C:\Java\jdk-21\bin\java.exe'
cargo test --locked -p g2b-pipeline --test ct_sym --test bytecode_layout --test standard_streams
cargo test --workspace --locked
```

The [standard stream test](../../crates/g2b-pipeline/tests/standard_streams.rs) generates a small JAR to check a saved stream reference, redirected output and restoration. It requires `G2B_CT_SYM` and `G2B_TEST_JAVA` and runs without a native sample.

**Native differential tests**

The [fixtures directory](../../tests/fixtures) contains Java source files. Build the corresponding PE64 executables with the supported GraalVM layout before running the differential tests. These tests execute both the native binary and the generated JAR, then compare stdout and exit codes for several inputs. Set these variables only for trusted benchmarks you built.

| Variable | Fixture | Coverage |
| --- | --- | --- |
| `G2B_TEST_PE` | [BenchM1](../../tests/fixtures/BenchM1.java) | Integers, arrays and loops |
| `G2B_TEST_PE_M2` | [BenchM2Oop](../../tests/fixtures/BenchM2Oop.java) | Inheritance, exceptions and floating point |
| `G2B_TEST_PE_M3` | [BenchM3Lambda](../../tests/fixtures/BenchM3Lambda.java) | Lambdas and bit operations |
| `G2B_TEST_PE_M4` | [BenchM4Jdk](../../tests/fixtures/BenchM4Jdk.java) | JDK calls and collections |

```powershell
$env:G2B_TEST_PE = 'C:\bench\bench_m1.exe'
$env:G2B_TEST_PE_M2 = 'C:\bench\bench_m2.exe'
$env:G2B_TEST_PE_M3 = 'C:\bench\bench_m3.exe'
$env:G2B_TEST_PE_M4 = 'C:\bench\bench_m4.exe'
cargo test --locked -p g2b-pipeline --test e2e_differential
```

A missing benchmark variable makes that case return early, which Cargo still reports as a pass. Configure only the fixtures you have. See the [test implementation](../../crates/g2b-pipeline/tests/e2e_differential.rs) for details.

<a name="rust-api"></a>

## Rust API

In a Rust project depending on `g2b-ir` and `g2b-pipeline`, use `LiftOptions` to select the release and signature archive for one lift. This example reads `G2B_CT_SYM`. Omit `with_ct_sym` and the environment lookup to use automatic discovery.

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

Use `LiftPipeline::lift_to_ir` for the intermediate representation alone. To inspect JDK signatures independently, build an index with `JdkSymbols::from_ct_sym(path, 21)?` and call `release()` to get the release actually loaded.
