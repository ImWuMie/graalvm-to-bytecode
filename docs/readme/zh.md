# graalvm-to-bytecode (g2b)

[英文版](en.md) · [使用手册](../usages/zh.md) · [命令参考](../usages/zh.md#commands) · [JDK 配置](../usages/zh.md#jdk) · [常见问题](../usages/zh.md#troubleshooting)

**将 Windows x64 的 GraalVM Native Image 还原为 JVM 字节码。**

`g2b` 是用 Rust 编写的静态分析工具。它读取 PE 文件中的 SubstrateVM 元数据、镜像堆和机器码，重建类、方法与资源，并将结果写入 JAR。你也可以单独查看类信息，或对照某个方法的反汇编与 Java 中间表示（JIR）。

## 支持范围

| 项目 | 说明 |
| --- | --- |
| 输入 | 内置布局对应 Oracle GraalVM 25、Windows PE64、x86-64、Serial GC 和压缩引用。 |
| 输出 | 默认生成 Java 25 字节码（类文件版本 69）。指定 `--target-java 21` 可生成 Java 21 字节码（类文件版本 65）。 |
| JDK 签名 | `lift` 和 `dump-ir` 从 `lib/ct.sym` 加载目标版本的 API 签名。其他三个命令和 Rust 构建无需此文件。 |
| 运行方式 | 五个命令都不会运行输入程序。`verify` 在 Rust 中检查类文件结构。 |

`--target-java` 只改变目标 API 和字节码版本，输入仍须符合内置布局。当前解析器读取 PE64，其他 GraalVM 布局、垃圾收集器和处理器架构尚未验证。

## 快速开始

在项目根目录打开 PowerShell，使用支持 Rust 2024 的近期稳定版工具链。将 `$image` 改为输入文件的路径。下面的示例通过 `JAVA_HOME` 或 `PATH` 查找 JDK，也可[显式指定 ct.sym](../usages/zh.md#jdk)。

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

先看 `inspect` 的 `Profile`、`Main-Class` 和 `Exported Classes`，再查看 `app-21.json` 中的 `diagnostics`。可以用 `javap` 或 Recaf 检查 JAR 中的类。对于不可信的程序，建议只做静态检查。

## 如何解读结果

- **构造器**　工具根据对象布局、初始化写入和可用参数，从 JDK 签名中选择可访问的构造器或工厂方法。即使签名匹配，推断出的参数值仍可能有误。
- **标准输出与错误输出**　工具沿镜像堆中的输出流追踪文件描述符，区分 `System.out` 和 `System.err`。只有确认了对应的静态字段，才会把写入还原为 `System.setOut` 或 `System.setErr`。自定义流的目标可能无法恢复。
- **控制流**　工具自动整理循环、条件分支、`switch` 和异常处理区间。比较布局时，可以用 [CheckLayout.java](../../tests/CheckLayout.java) 直接统计字节码中的跳转。
- **还原边界**　AOT 编译可能消除原始名称、方法边界和中间值。未映射的运行时调用或不支持的指令可能留下占位值。[验证指南](../usages/zh.md#verification) 介绍了结构检查、JVM 校验和运行结果对比各自能验证什么。

## 项目结构

| 模块 | 职责 |
| --- | --- |
| [g2b-binary](../../crates/g2b-binary) | 读取 PE64 文件、节区、函数边界及外部符号 |
| [g2b-svm](../../crates/g2b-svm) | 解析镜像堆、类元数据、编译方法和异常信息 |
| [g2b-arch](../../crates/g2b-arch) | 解码 x86-64 指令，描述 Windows x64 调用约定 |
| [g2b-ir](../../crates/g2b-ir) | 推断签名与字段，重建 JIR，优化控制流 |
| [g2b-jvm](../../crates/g2b-jvm) | 生成类文件、栈映射帧与 JAR，检查输出结构 |
| [g2b-pipeline](../../crates/g2b-pipeline) | 提供 Rust 接口、转储与诊断报告 |
| [g2b-cli](../../crates/g2b-cli) | 解析命令行参数并输出结果 |

## 开发与测试

```powershell
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
```

部分测试需要本机 JVM 或预先构建的基准程序。未设置对应环境变量时，这些测试会提前返回。参见[测试配置](../usages/zh.md#tests)和 [Rust API 示例](../usages/zh.md#rust-api)。

## 许可证

本项目采用 [Mozilla Public License 2.0（MPL-2.0）](../../LICENSE)，涵盖 `g2b` 命令行工具和工作区内的所有 Rust 库。
