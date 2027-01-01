# graalvm-to-bytecode (g2b)

[Chinese version](zh.md) · [Usage guide](../usages/en.md) · [Commands](../usages/en.md#commands) · [JDK setup](../usages/en.md#jdk) · [Troubleshooting](../usages/en.md#troubleshooting)

**Recover JVM bytecode from Windows x64 GraalVM Native Image executables.**

`g2b` is a static analysis tool written in Rust. It reads SubstrateVM metadata, the image heap and machine code from a PE file, then reconstructs classes, methods and resources in a JAR. You can also inspect class metadata or compare a method’s disassembly with its Java intermediate representation (JIR).

## Scope

| Area | Details |
| --- | --- |
| Input | The built-in layout targets Oracle GraalVM 25 on Windows PE64 with x86-64 code, Serial GC and compressed references. |
| Output | The default output targets Java 25 (classfile 69). Use `--target-java 21` for Java 21 (classfile 65). |
| JDK signatures | `lift` and `dump-ir` read API signatures from `lib/ct.sym`. The other three commands and the Rust build work without it. |
| Execution | None of the five commands runs the input program. `verify` checks classfile structure in Rust. |

`--target-java` selects the requested APIs and classfile version. The input must still match the built-in layout. The current parser reads PE64. Other GraalVM layouts, garbage collectors and processor architectures are untested.

## Quick start

Open PowerShell in the project root with a recent stable Rust toolchain that supports the 2024 edition. Set `$image` to your executable. The example finds the JDK through `JAVA_HOME` or `PATH`. You can also [specify ct.sym explicitly](../usages/en.md#jdk).

```powershell
cargo build --release --locked --bin g2b
if ($LASTEXITCODE -ne 0) { throw 'Build failed' }
$g2b = '.\target\release\g2b.exe'
$image = '.\app.exe'

& $g2b inspect $image
if ($LASTEXITCODE -ne 0) { throw 'Inspection failed' }
& $g2b lift $image -o .\app-21.jar --target-java 21 --report .\app-21.json
if ($LASTEXITCODE -ne 0) { throw 'Lift failed' }
& $g2b verify .\app-21.jar
```

Start with `Profile`, `Main-Class` and `Exported Classes` in the inspection output, then review `diagnostics` in `app-21.json`. Use `javap` or Recaf to inspect the classes in the JAR. Use static inspection for untrusted programs.

## Reading the result

- **Constructors** — The lifter uses object layout, initialization stores and available arguments to select accessible constructors or factory methods from JDK signatures. Argument values may still be uncertain even when a signature matches.
- **Standard streams** — The lifter follows output streams to their file descriptors in the image heap to distinguish `System.out` from `System.err`. It emits `System.setOut` or `System.setErr` only for writes to an identified system field. Custom stream destinations may be unrecoverable.
- **Control flow** — The lifter arranges loops, conditional branches, switches and exception regions automatically. [CheckLayout.java](../../tests/CheckLayout.java) measures jumps directly in the bytecode.
- **Recovery limits** — AOT compilation can erase names, method boundaries and intermediate values. Unmapped runtime calls or unsupported instructions can leave placeholders. The [verification guide](../usages/en.md#verification) explains what structural checks, JVM verification and behavioral comparisons each cover.

## Workspace

| Crate | Responsibility |
| --- | --- |
| [g2b-binary](../../crates/g2b-binary) | Read PE64 sections, function boundaries and external symbols |
| [g2b-svm](../../crates/g2b-svm) | Decode the image heap, class metadata, compiled methods and exception data |
| [g2b-arch](../../crates/g2b-arch) | Decode x86-64 instructions and model the Windows x64 calling convention |
| [g2b-ir](../../crates/g2b-ir) | Infer signatures and fields, reconstruct JIR and simplify control flow |
| [g2b-jvm](../../crates/g2b-jvm) | Emit classfiles, stack map frames and JARs, and check their structure |
| [g2b-pipeline](../../crates/g2b-pipeline) | Provide the Rust API, dumps and diagnostic reports |
| [g2b-cli](../../crates/g2b-cli) | Parse CLI arguments and print results |

## Development and tests

```powershell
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
```

Some tests require a local JVM or prebuilt benchmark executables. They return early when the corresponding environment variables are unset. See [test setup](../usages/en.md#tests) and the [Rust API example](../usages/en.md#rust-api).

## License

This project, including the `g2b` CLI and all Rust libraries in the workspace, is licensed under the [Mozilla Public License 2.0 (MPL-2.0)](../../LICENSE).
