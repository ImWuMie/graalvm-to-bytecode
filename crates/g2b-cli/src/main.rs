use std::fs;
use std::path::PathBuf;

use anyhow::Context;
use clap::{Args, Parser, Subcommand};
use g2b_ir::{ClassFilter, LiftOptions};
use g2b_pipeline::LiftPipeline;

#[derive(Parser)]
#[command(
    name = "g2b",
    version,
    about = "Recover JVM bytecode from a Windows x64 GraalVM Native Image"
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Args)]
struct JdkOptions {
    /// Java API and classfile target (defaults to the image's JDK release)
    #[arg(long)]
    target_java: Option<u16>,
    /// JDK lib/ct.sym archive (defaults to G2B_CT_SYM, JAVA_HOME or PATH)
    #[arg(long)]
    ct_sym: Option<PathBuf>,
}

impl JdkOptions {
    fn lift_options(self, filter: ClassFilter, strict: bool) -> LiftOptions {
        let options = LiftOptions::new(filter, strict, self.target_java);
        match self.ct_sym {
            Some(path) => options.with_ct_sym(path),
            None => options,
        }
    }
}

#[derive(Args)]
struct ClassOptions {
    /// Keep classes with this dotted prefix (repeatable, takes precedence over --exclude)
    #[arg(long, value_name = "PREFIX")]
    include: Vec<String>,
    /// Replace the default exclusions with these dotted prefixes (repeatable)
    #[arg(long, value_name = "PREFIX")]
    exclude: Vec<String>,
}

impl ClassOptions {
    fn into_filter(self) -> ClassFilter {
        if self.include.is_empty() && self.exclude.is_empty() {
            ClassFilter::default_app_filter()
        } else {
            ClassFilter::new(self.include, self.exclude)
        }
    }
}

#[derive(Subcommand)]
enum Commands {
    /// Recover classes and resources and write a JAR
    Lift {
        /// Native Image PE64 executable
        input: PathBuf,
        /// Destination JAR
        #[arg(short, long)]
        output: PathBuf,
        #[command(flatten)]
        jdk: JdkOptions,
        #[command(flatten)]
        classes: ClassOptions,
        /// Validate a JSON symbol map (only dump-ir uses the names)
        #[arg(long)]
        symbols: Option<PathBuf>,
        /// Fail on unsupported instructions, unresolved calls or missing constructor arguments
        #[arg(long)]
        strict: bool,
        /// Write a JSON summary and diagnostics after a successful lift
        #[arg(long)]
        report: Option<PathBuf>,
    },
    /// Show image metadata, the entry class and matching class names
    Inspect {
        /// Native Image PE64 executable
        input: PathBuf,
        #[command(flatten)]
        classes: ClassOptions,
    },
    /// Print disassembly and Java intermediate representation (JIR)
    DumpIr {
        /// Native Image PE64 executable
        input: PathBuf,
        #[command(flatten)]
        jdk: JdkOptions,
        /// Case-sensitive substring of a qualified method name
        #[arg(long)]
        method: String,
        /// Annotate unresolved branch targets with names from a JSON symbol map
        #[arg(long)]
        symbols: Option<PathBuf>,
    },
    /// Print matching image-heap class metadata as JSON
    DumpHeap {
        /// Native Image PE64 executable
        input: PathBuf,
        /// Case-sensitive substring of a class name
        #[arg(long)]
        class: String,
    },
    /// Check classfile structure in a JAR without starting a JVM
    Verify {
        /// Input JAR
        jar: PathBuf,
    },
}

fn main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Commands::Lift {
            input,
            output,
            jdk,
            classes,
            symbols,
            strict,
            report,
        } => {
            let options = jdk.lift_options(classes.into_filter(), strict);
            let res = LiftPipeline::lift_to_jar_with_symbols(
                &input,
                &output,
                &options,
                symbols.as_deref(),
            )?;
            println!("Profile:      {}", res.get_profile_name());
            println!("Main-Class:   {:?}", res.get_main_class());
            println!("Classes:      {}", res.get_class_count());
            println!("Methods:      {}", res.get_method_count());
            println!("JIR Blocks:   {}", res.get_block_count());
            println!("Switches:     {}", res.get_switch_count());
            println!("Loops:        {}", res.get_loop_count());
            println!("Resources:    {}", res.get_resource_count());
            println!("Lambda Indy:  {}", res.get_lambda_indy_count());
            println!("Classfile v:  {}", res.get_classfile_major_version());
            println!("JDK Bridge:   {}", res.needs_jdk_bridge());
            println!("Diagnostics:  {}", res.get_diagnostics().len());
            for d in res.get_diagnostics() {
                println!(
                    "  [{}] {} @ 0x{:x}: {}",
                    d.get_severity(),
                    d.get_method(),
                    d.get_va(),
                    d.get_message()
                );
            }
            if let Some(report_path) = report {
                let json = serde_json::to_string_pretty(&res)?;
                fs::write(&report_path, json).with_context(|| {
                    format!("failed to write report to {}", report_path.display())
                })?;
            }
            println!("Output JAR:   {}", output.display());
        }
        Commands::Inspect { input, classes } => {
            let summary = LiftPipeline::inspect(&input, &classes.into_filter())?;
            println!("Profile:          {}", summary.get_profile_name());
            println!("JDK Major:        {}", summary.get_jdk_major_version());
            println!("DynamicHubs:      {}", summary.get_hub_count());
            println!("Compiled Methods: {}", summary.get_method_count());
            println!("Main-Class:       {:?}", summary.get_main_class());
            println!("Exported Classes: {:?}", summary.get_exported_classes());
        }
        Commands::DumpIr {
            input,
            jdk,
            method,
            symbols,
        } => {
            let options = jdk.lift_options(ClassFilter::default_app_filter(), false);
            let text = LiftPipeline::dump_method_ir_with_symbols(
                &input,
                &method,
                &options,
                symbols.as_deref(),
            )?;
            print!("{text}");
        }
        Commands::DumpHeap { input, class } => {
            let entries = LiftPipeline::dump_heap(&input, &class)?;
            println!("{}", serde_json::to_string_pretty(&entries)?);
        }
        Commands::Verify { jar } => {
            let summary = LiftPipeline::verify_jar(&jar)?;
            println!("Verified JAR:     {}", jar.display());
            println!("Classes:          {}", summary.get_class_count());
            println!("Methods:          {}", summary.get_method_count());
            println!("Classfile Major:  {}", summary.get_major_version());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::CommandFactory;

    #[test]
    fn command_line_is_consistent() {
        Cli::command().debug_assert();
    }

    #[test]
    fn filters_preserve_the_default_and_custom_prefix_rules() {
        let parse = |args: &[&str]| {
            let cli =
                Cli::try_parse_from(["g2b", "inspect", "app.exe"].iter().chain(args)).unwrap();
            let Commands::Inspect { classes, .. } = cli.command else {
                unreachable!()
            };
            classes.into_filter()
        };
        let default = parse(&[]);
        assert!(default.should_export("example.Main"));
        assert!(!default.should_export("java.lang.String"));

        let custom = parse(&["--exclude", "example.internal.", "--exclude", "other."]);
        assert!(!custom.should_export("example.internal.Helper"));
        assert!(!custom.should_export("other.Helper"));
        assert!(custom.should_export("java.lang.String"));

        let included = parse(&[
            "--include",
            "example.",
            "--include",
            "other.",
            "--exclude",
            "example.",
        ]);
        assert!(included.should_export("example.Main"));
        assert!(included.should_export("other.Helper"));
        assert!(!included.should_export("example2.Main"));
    }
}
