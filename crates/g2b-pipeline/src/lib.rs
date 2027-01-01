use std::path::Path;

use g2b_arch::{InstructionDecoder, SvmWin64Abi, X86_64Decoder};
use g2b_binary::{BinaryImage, MapSymbolProvider, PeImage, SymbolProvider};
use g2b_ir::{
    ClassFilter, JirExpr, JirModule, JirStmt, JirTerminator, LiftDiagnostic, LiftOptions,
    ModuleLifter,
};
use g2b_jvm::{JarPackager, VerificationSummary};
use g2b_svm::{SvmBootstrapper, SvmMetadata};
use serde::{Deserialize, Serialize};
use thiserror::Error;

pub type PipelineResult<T> = Result<T, PipelineError>;

#[derive(Debug, Error)]
pub enum PipelineError {
    #[error("binary error: {0}")]
    Binary(#[from] g2b_binary::BinaryError),
    #[error("svm error: {0}")]
    Svm(#[from] g2b_svm::SvmError),
    #[error("ir error: {0}")]
    Ir(#[from] g2b_ir::IrError),
    #[error("jvm error: {0}")]
    Jvm(#[from] g2b_jvm::JvmError),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InspectSummary {
    profile_name: String,
    jdk_major_version: u16,
    hub_count: usize,
    method_count: usize,
    main_class: Option<String>,
    exported_classes: Vec<String>,
}

impl InspectSummary {
    pub fn get_profile_name(&self) -> &str {
        &self.profile_name
    }

    pub fn get_jdk_major_version(&self) -> u16 {
        self.jdk_major_version
    }

    pub fn get_hub_count(&self) -> usize {
        self.hub_count
    }

    pub fn get_method_count(&self) -> usize {
        self.method_count
    }

    pub fn get_main_class(&self) -> Option<&str> {
        self.main_class.as_deref()
    }

    pub fn get_exported_classes(&self) -> &[String] {
        &self.exported_classes
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LiftReport {
    profile_name: String,
    main_class: Option<String>,
    class_count: usize,
    method_count: usize,
    block_count: usize,
    switch_count: usize,
    loop_count: usize,
    resource_count: usize,
    lambda_indy_count: usize,
    classfile_major_version: u16,
    needs_jdk_bridge: bool,
    diagnostics: Vec<LiftDiagnostic>,
}

impl LiftReport {
    pub fn get_profile_name(&self) -> &str {
        &self.profile_name
    }

    pub fn get_main_class(&self) -> Option<&str> {
        self.main_class.as_deref()
    }

    pub fn get_class_count(&self) -> usize {
        self.class_count
    }

    pub fn get_method_count(&self) -> usize {
        self.method_count
    }

    pub fn get_block_count(&self) -> usize {
        self.block_count
    }

    pub fn get_switch_count(&self) -> usize {
        self.switch_count
    }

    pub fn get_loop_count(&self) -> usize {
        self.loop_count
    }

    pub fn get_resource_count(&self) -> usize {
        self.resource_count
    }

    pub fn get_lambda_indy_count(&self) -> usize {
        self.lambda_indy_count
    }

    pub fn get_classfile_major_version(&self) -> u16 {
        self.classfile_major_version
    }

    pub fn needs_jdk_bridge(&self) -> bool {
        self.needs_jdk_bridge
    }

    pub fn get_diagnostics(&self) -> &[LiftDiagnostic] {
        &self.diagnostics
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HeapClassDump {
    class_name: String,
    super_name: Option<String>,
    source_file: Option<String>,
    vtable_len: usize,
    modifiers: u32,
    static_prim_bytes: usize,
    static_obj_slots: usize,
}

pub struct LiftPipeline;

impl LiftPipeline {
    pub fn lift_to_jar(
        input_pe: impl AsRef<Path>,
        output_jar: impl AsRef<Path>,
        options: &LiftOptions,
    ) -> PipelineResult<LiftReport> {
        Self::lift_to_jar_with_symbols(input_pe, output_jar, options, None)
    }

    /// Validate an optional symbol file before lifting. Only the disassembly
    /// uses external symbols, so class and method names still come from SVM.
    pub fn lift_to_jar_with_symbols(
        input_pe: impl AsRef<Path>,
        output_jar: impl AsRef<Path>,
        options: &LiftOptions,
        symbols_path: Option<&Path>,
    ) -> PipelineResult<LiftReport> {
        let prof = std::env::var_os("G2B_PROFILE").is_some();
        let t0 = std::time::Instant::now();
        let pe = PeImage::from_file(input_pe)?;
        if let Some(path) = symbols_path {
            MapSymbolProvider::from_json_file(path)?;
        }
        let t_pe = t0.elapsed();
        let t1 = std::time::Instant::now();
        let meta = SvmBootstrapper::with_default_profile().bootstrap(&pe)?;
        let t_boot = t1.elapsed();
        let decoder = X86_64Decoder::new();
        let abi = SvmWin64Abi::new();
        let t2 = std::time::Instant::now();
        let module = ModuleLifter::lift(&pe, &meta, &decoder, &abi, options)?;
        let t_lift = t2.elapsed();
        let t3 = std::time::Instant::now();
        let summary = JarPackager::emit_module_to_jar(&module, output_jar)?;
        let t_jar = t3.elapsed();
        if prof {
            eprintln!(
                "[g2b-prof] total={:.2}s pe={:.2}s bootstrap={:.2}s lift={:.2}s emit_jar={:.2}s",
                t0.elapsed().as_secs_f64(),
                t_pe.as_secs_f64(),
                t_boot.as_secs_f64(),
                t_lift.as_secs_f64(),
                t_jar.as_secs_f64(),
            );
        }
        let lambda_indy_count = Self::count_lambda_indys(&module);
        let (block_count, switch_count, loop_count) = Self::count_cfg_metrics(&module);

        Ok(LiftReport {
            profile_name: meta.get_profile_name().to_string(),
            main_class: module.get_main_class().map(|s| s.to_string()),
            class_count: summary.get_class_count(),
            method_count: summary.get_method_count(),
            block_count,
            switch_count,
            loop_count,
            resource_count: module.get_resources().len(),
            lambda_indy_count,
            classfile_major_version: summary.get_major_version(),
            needs_jdk_bridge: module.needs_jdk_bridge(),
            diagnostics: module.get_diagnostics().to_vec(),
        })
    }

    pub fn lift_to_ir(
        input_pe: impl AsRef<Path>,
        options: &LiftOptions,
    ) -> PipelineResult<JirModule> {
        let pe = PeImage::from_file(input_pe)?;
        let meta = SvmBootstrapper::with_default_profile().bootstrap(&pe)?;
        let decoder = X86_64Decoder::new();
        let abi = SvmWin64Abi::new();
        Ok(ModuleLifter::lift(&pe, &meta, &decoder, &abi, options)?)
    }

    pub fn inspect(
        input_pe: impl AsRef<Path>,
        filter: &ClassFilter,
    ) -> PipelineResult<InspectSummary> {
        let pe = PeImage::from_file(input_pe)?;
        let meta = SvmBootstrapper::with_default_profile().bootstrap(&pe)?;
        let mut exported: Vec<String> = meta
            .get_hubs()
            .iter()
            .filter(|h| filter.should_export(h.get_name()) && !h.is_primitive())
            .map(|h| h.get_name().to_string())
            .collect();
        exported.sort();

        Ok(InspectSummary {
            profile_name: meta.get_profile_name().to_string(),
            jdk_major_version: meta.get_jdk_major_version(),
            hub_count: meta.get_hubs().len(),
            method_count: meta.get_code_info().get_methods().len(),
            main_class: meta.get_main_class().map(|s| s.to_string()),
            exported_classes: exported,
        })
    }

    pub fn dump_method_ir(
        input_pe: impl AsRef<Path>,
        method_pattern: &str,
        options: &LiftOptions,
    ) -> PipelineResult<String> {
        Self::dump_method_ir_with_symbols(input_pe, method_pattern, options, None)
    }

    pub fn dump_method_ir_with_symbols(
        input_pe: impl AsRef<Path>,
        method_pattern: &str,
        options: &LiftOptions,
        symbols_path: Option<&Path>,
    ) -> PipelineResult<String> {
        let pe = PeImage::from_file(&input_pe)?;
        let extra_symbols = symbols_path
            .map(MapSymbolProvider::from_json_file)
            .transpose()?;
        let meta = SvmBootstrapper::with_default_profile().bootstrap(&pe)?;
        let decoder = X86_64Decoder::new();
        let abi = SvmWin64Abi::new();
        let mut out = String::new();

        for m in meta.get_code_info().get_methods() {
            let qname = m.get_qualified_name();
            if !qname.contains(method_pattern) {
                continue;
            }
            out.push_str(&format!(
                "=== DISASM {} [0x{:x}..0x{:x}] (size={}B, frame={}B) ===\n",
                qname,
                m.get_start_va(),
                m.get_end_va(),
                m.get_end_va().saturating_sub(m.get_start_va()),
                m.get_frame_size()
            ));
            let len = m.get_end_va().saturating_sub(m.get_start_va()) as usize;
            if let Ok(bytes) = pe.read_bytes_at_va(m.get_start_va(), len)
                && let Ok(instrs) = decoder.decode_block(bytes, m.get_start_va())
            {
                for ins in instrs {
                    let mut note = String::new();
                    if let Some(g2b_arch::Operand::BranchTarget(target)) =
                        ins.get_operands().first()
                    {
                        if let Some(callee) = meta.get_code_info().find_method_at(*target) {
                            note = format!("  ; -> {}", callee.get_qualified_name());
                        } else if let Some(ref sym) = extra_symbols
                            && let Some(name) = sym.resolve_address(*target)
                        {
                            note = format!("  ; -> {name}");
                        }
                    }
                    out.push_str(&format!(
                        "  0x{:09x}: {:42}{}\n",
                        ins.get_address(),
                        ins.get_text(),
                        note
                    ));
                }
            }
        }

        let module = ModuleLifter::lift(&pe, &meta, &decoder, &abi, options)?;
        for cls in module.get_classes() {
            for m in cls.get_methods() {
                let qn = format!(
                    "{}.{}",
                    cls.get_internal_name().replace('/', "."),
                    m.get_name()
                );
                if !qn.contains(method_pattern) {
                    continue;
                }
                out.push_str(&format!(
                    "\n=== JIR {} {} ===\n",
                    qn,
                    m.get_signature().get_descriptor()
                ));
                for loc in m.get_locals() {
                    out.push_str(&format!(
                        "  local #{}: {} : {:?} (param={})\n",
                        loc.get_id().0,
                        loc.get_name(),
                        loc.get_java_type(),
                        loc.is_param()
                    ));
                }
                for eh in m.get_exception_handlers() {
                    out.push_str(&format!(
                        "  CATCH B{} -> B{} ({:?})\n",
                        eh.get_try_block().0,
                        eh.get_handler_block().0,
                        eh.get_catch_type()
                    ));
                }
                for lp in m.get_loops() {
                    out.push_str(&format!(
                        "  LOOP header=B{} depth={} latches={:?} body={:?} exits={:?}\n",
                        lp.get_header().0,
                        lp.get_depth(),
                        lp.get_latches().iter().map(|b| b.0).collect::<Vec<_>>(),
                        lp.get_body().iter().map(|b| b.0).collect::<Vec<_>>(),
                        lp.get_exits().iter().map(|b| b.0).collect::<Vec<_>>()
                    ));
                }
                for blk in m.get_blocks() {
                    out.push_str(&format!(
                        "  B{} (0x{:x}, catch={:?}):\n",
                        blk.get_id().0,
                        blk.get_source_va(),
                        blk.get_exception_catch_local()
                    ));
                    for stmt in blk.get_stmts() {
                        out.push_str(&format!("    {stmt:?}\n"));
                    }
                    out.push_str(&format!("    TERM: {:?}\n", blk.get_terminator()));
                }
            }
        }

        Ok(out)
    }

    pub fn dump_heap(
        input_pe: impl AsRef<Path>,
        class_pattern: &str,
    ) -> PipelineResult<Vec<HeapClassDump>> {
        let pe = PeImage::from_file(input_pe)?;
        let meta: SvmMetadata = SvmBootstrapper::with_default_profile().bootstrap(&pe)?;
        let prim_len = meta.get_static_fields().get_primitive_bytes().len();
        let obj_len = meta.get_static_fields().get_object_refs().len();
        let mut results = Vec::new();
        for hub in meta.get_hubs() {
            if !hub.get_name().contains(class_pattern) {
                continue;
            }
            results.push(HeapClassDump {
                class_name: hub.get_name().to_string(),
                super_name: hub.get_super_name().map(|s| s.to_string()),
                source_file: hub.get_source_file_name().map(|s| s.to_string()),
                vtable_len: hub.get_vtable().len(),
                modifiers: hub.get_modifiers(),
                static_prim_bytes: prim_len,
                static_obj_slots: obj_len,
            });
        }
        Ok(results)
    }

    pub fn verify_jar(jar_path: impl AsRef<Path>) -> PipelineResult<VerificationSummary> {
        Ok(JarPackager::verify_jar(jar_path)?)
    }

    fn count_cfg_metrics(module: &JirModule) -> (usize, usize, usize) {
        let mut blocks = 0usize;
        let mut switches = 0usize;
        let mut loops = 0usize;
        for cls in module.get_classes() {
            for m in cls.get_methods() {
                blocks += m.get_blocks().len();
                loops += m.get_loops().len();
                for blk in m.get_blocks() {
                    if matches!(
                        blk.get_terminator(),
                        JirTerminator::TableSwitch { .. } | JirTerminator::LookupSwitch { .. }
                    ) {
                        switches += 1;
                    }
                }
            }
        }
        (blocks, switches, loops)
    }

    fn count_lambda_indys(module: &JirModule) -> usize {
        let mut count = 0usize;
        for cls in module.get_classes() {
            for m in cls.get_methods() {
                for blk in m.get_blocks() {
                    for stmt in blk.get_stmts() {
                        match stmt {
                            JirStmt::Assign { expr, .. }
                            | JirStmt::StoreStatic { value: expr, .. } => {
                                count += Self::count_lambda_in_expr(expr);
                            }
                            JirStmt::StoreField { object, value, .. } => {
                                count += Self::count_lambda_in_expr(object);
                                count += Self::count_lambda_in_expr(value);
                            }
                            JirStmt::StoreArray {
                                array,
                                index,
                                value,
                                ..
                            } => {
                                count += Self::count_lambda_in_expr(array);
                                count += Self::count_lambda_in_expr(index);
                                count += Self::count_lambda_in_expr(value);
                            }
                            JirStmt::Invoke { args, .. }
                            | JirStmt::NewInstance { args, .. }
                            | JirStmt::StringConcat { args, .. } => {
                                for a in args {
                                    count += Self::count_lambda_in_expr(a);
                                }
                            }
                            JirStmt::DiagnosticStub { .. } => {}
                        }
                    }
                    match blk.get_terminator() {
                        JirTerminator::CondBranch { lhs, rhs, .. } => {
                            count += Self::count_lambda_in_expr(lhs);
                            count += Self::count_lambda_in_expr(rhs);
                        }
                        JirTerminator::Return(Some(e))
                        | JirTerminator::Rethrow(e)
                        | JirTerminator::TableSwitch { index: e, .. }
                        | JirTerminator::LookupSwitch { key: e, .. } => {
                            count += Self::count_lambda_in_expr(e);
                        }
                        _ => {}
                    }
                }
            }
        }
        count
    }

    fn count_lambda_in_expr(expr: &JirExpr) -> usize {
        match expr {
            JirExpr::InvokeDynamicLambda { captured_args, .. } => {
                1 + captured_args
                    .iter()
                    .map(Self::count_lambda_in_expr)
                    .sum::<usize>()
            }
            JirExpr::Invoke { args, .. } => args.iter().map(Self::count_lambda_in_expr).sum(),
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::count_lambda_in_expr(object),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => Self::count_lambda_in_expr(array) + Self::count_lambda_in_expr(index),
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::count_lambda_in_expr(lhs) + Self::count_lambda_in_expr(rhs)
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::count_lambda_in_expr(lhs)
                    + Self::count_lambda_in_expr(rhs)
                    + Self::count_lambda_in_expr(true_val)
                    + Self::count_lambda_in_expr(false_val)
            }
            _ => 0,
        }
    }
}
