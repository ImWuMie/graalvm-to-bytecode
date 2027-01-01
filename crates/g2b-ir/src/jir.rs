use std::collections::HashMap;

use serde::{Deserialize, Serialize};

use crate::{FieldSpec, JavaType, MethodSignature};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct LocalId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct BlockId(pub u32);

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JirLocal {
    id: LocalId,
    name: String,
    java_type: JavaType,
    is_param: bool,
}

impl JirLocal {
    pub fn new(id: LocalId, name: String, java_type: JavaType, is_param: bool) -> Self {
        Self {
            id,
            name,
            java_type,
            is_param,
        }
    }

    pub fn get_id(&self) -> LocalId {
        self.id
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_java_type(&self) -> &JavaType {
        &self.java_type
    }

    pub fn is_param(&self) -> bool {
        self.is_param
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    BitNot,
    I2L,
    U32ToL,
    L2I,
    I2B,
    I2S,
    I2C,
    I2F,
    I2D,
    L2F,
    L2D,
    F2I,
    F2L,
    F2D,
    D2I,
    D2L,
    D2F,
    DoubleToRawLongBits,
    LongBitsToDouble,
    FloatToRawIntBits,
    IntBitsToFloat,
    Sqrt,
    Floor,
    Ceil,
    Rint,
    PopCnt,
    LzCnt,
    TzCnt,
    Bswap,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    UShr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum JirCmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    UnsignedLt,
    UnsignedLe,
    UnsignedGt,
    UnsignedGe,
}

impl JirCmp {
    pub fn invert(&self) -> Self {
        match self {
            JirCmp::Eq => JirCmp::Ne,
            JirCmp::Ne => JirCmp::Eq,
            JirCmp::Lt => JirCmp::Ge,
            JirCmp::Le => JirCmp::Gt,
            JirCmp::Gt => JirCmp::Le,
            JirCmp::Ge => JirCmp::Lt,
            JirCmp::UnsignedLt => JirCmp::UnsignedGe,
            JirCmp::UnsignedLe => JirCmp::UnsignedGt,
            JirCmp::UnsignedGt => JirCmp::UnsignedLe,
            JirCmp::UnsignedGe => JirCmp::UnsignedLt,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum InvokeKind {
    Static,
    Virtual,
    Special,
    Interface,
    StaticInterface,
}

impl InvokeKind {
    pub fn is_static(self) -> bool {
        matches!(self, Self::Static | Self::StaticInterface)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LambdaDesugarInfo {
    interface_name: String,
    sam_name: String,
    sam_descriptor: String,
    impl_owner: String,
    impl_name: String,
    impl_descriptor: String,
    impl_is_static: bool,
    captured_types: Vec<JavaType>,
}

impl LambdaDesugarInfo {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        interface_name: String,
        sam_name: String,
        sam_descriptor: String,
        impl_owner: String,
        impl_name: String,
        impl_descriptor: String,
        impl_is_static: bool,
        captured_types: Vec<JavaType>,
    ) -> Self {
        Self {
            interface_name,
            sam_name,
            sam_descriptor,
            impl_owner,
            impl_name,
            impl_descriptor,
            impl_is_static,
            captured_types,
        }
    }

    pub fn get_interface_name(&self) -> &str {
        &self.interface_name
    }

    pub fn get_sam_name(&self) -> &str {
        &self.sam_name
    }

    pub fn get_sam_descriptor(&self) -> &str {
        &self.sam_descriptor
    }

    pub fn get_impl_owner(&self) -> &str {
        &self.impl_owner
    }

    pub fn get_impl_name(&self) -> &str {
        &self.impl_name
    }

    pub fn get_impl_descriptor(&self) -> &str {
        &self.impl_descriptor
    }

    pub fn is_impl_static(&self) -> bool {
        self.impl_is_static
    }

    pub fn get_captured_types(&self) -> &[JavaType] {
        &self.captured_types
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum JirExpr {
    Local(LocalId, JavaType),
    ConstInt(i32),
    ConstLong(i64),
    ConstFloat(f32),
    ConstDouble(f64),
    ConstNull,
    ConstString(String),
    ConstClass(String),
    LoadStatic {
        owner: String,
        name: String,
        desc: String,
        java_type: JavaType,
    },
    LoadField {
        object: Box<JirExpr>,
        owner: String,
        name: String,
        desc: String,
        java_type: JavaType,
    },
    ArrayLength(Box<JirExpr>),
    LoadArray {
        array: Box<JirExpr>,
        index: Box<JirExpr>,
        elem_type: JavaType,
    },
    LoadUtf16CharLE {
        byte_array: Box<JirExpr>,
        byte_index: Box<JirExpr>,
    },
    StringUtf16Bytes(Box<JirExpr>),
    NewObject(String),
    NewArray {
        elem_type: JavaType,
        length: Box<JirExpr>,
    },
    InstanceOf {
        expr: Box<JirExpr>,
        class_name: String,
    },
    CheckCast {
        expr: Box<JirExpr>,
        class_name: String,
        java_type: JavaType,
    },
    Unary {
        op: UnaryOp,
        operand: Box<JirExpr>,
        java_type: JavaType,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<JirExpr>,
        rhs: Box<JirExpr>,
        java_type: JavaType,
    },
    Select {
        lhs: Box<JirExpr>,
        rhs: Box<JirExpr>,
        cmp: JirCmp,
        true_val: Box<JirExpr>,
        false_val: Box<JirExpr>,
        java_type: JavaType,
    },
    InvokeDynamicLambda {
        info: LambdaDesugarInfo,
        captured_args: Vec<JirExpr>,
    },
    Invoke {
        kind: InvokeKind,
        owner: String,
        name: String,
        desc: String,
        args: Vec<JirExpr>,
        return_type: JavaType,
    },
}

impl JirExpr {
    pub fn get_type(&self) -> JavaType {
        match self {
            JirExpr::Local(_, t) => t.clone(),
            JirExpr::ConstInt(_) => JavaType::Int,
            JirExpr::ConstLong(_) => JavaType::Long,
            JirExpr::ConstFloat(_) => JavaType::Float,
            JirExpr::ConstDouble(_) => JavaType::Double,
            JirExpr::ConstNull => JavaType::Null,
            JirExpr::ConstString(_) => JavaType::Object("java/lang/String".to_string()),
            JirExpr::ConstClass(_) => JavaType::Object("java/lang/Class".to_string()),
            JirExpr::LoadStatic { java_type, .. } => java_type.clone(),
            JirExpr::LoadField { java_type, .. } => java_type.clone(),
            JirExpr::ArrayLength(_) => JavaType::Int,
            JirExpr::LoadArray { elem_type, .. } => {
                if elem_type.is_int_like() {
                    JavaType::Int
                } else {
                    elem_type.clone()
                }
            }
            JirExpr::LoadUtf16CharLE { .. } => JavaType::Int,
            JirExpr::StringUtf16Bytes(_) => JavaType::Array(Box::new(JavaType::Byte)),
            JirExpr::NewObject(cls) => JavaType::from_hub_name(cls),
            JirExpr::NewArray { elem_type, .. } => JavaType::Array(Box::new(elem_type.clone())),
            JirExpr::InstanceOf { .. } => JavaType::Int,
            JirExpr::CheckCast { java_type, .. } => java_type.clone(),
            JirExpr::Unary { java_type, .. } => java_type.clone(),
            JirExpr::Binary { java_type, .. } => java_type.clone(),
            JirExpr::Select { java_type, .. } => java_type.clone(),
            JirExpr::InvokeDynamicLambda { info, .. } => {
                JavaType::Object(info.get_interface_name().to_string())
            }
            JirExpr::Invoke { return_type, .. } => return_type.clone(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum JirStmt {
    Assign {
        dst: LocalId,
        expr: JirExpr,
    },
    StoreStatic {
        owner: String,
        name: String,
        desc: String,
        value: JirExpr,
    },
    StoreField {
        object: JirExpr,
        owner: String,
        name: String,
        desc: String,
        value: JirExpr,
    },
    StoreArray {
        array: JirExpr,
        index: JirExpr,
        elem_type: JavaType,
        value: JirExpr,
    },
    Invoke {
        dst: Option<LocalId>,
        kind: InvokeKind,
        owner: String,
        name: String,
        desc: String,
        args: Vec<JirExpr>,
        return_type: JavaType,
    },
    NewInstance {
        dst: Option<LocalId>,
        class_name: String,
        desc: String,
        args: Vec<JirExpr>,
    },
    StringConcat {
        dst: LocalId,
        recipe: String,
        args: Vec<JirExpr>,
    },
    DiagnosticStub {
        message: String,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum JirTerminator {
    Goto(BlockId),
    CondBranch {
        lhs: JirExpr,
        rhs: JirExpr,
        cmp: JirCmp,
        true_target: BlockId,
        false_target: BlockId,
    },
    TableSwitch {
        index: JirExpr,
        low: i32,
        high: i32,
        targets: Vec<BlockId>,
        default_target: BlockId,
    },
    LookupSwitch {
        key: JirExpr,
        cases: Vec<(i32, BlockId)>,
        default_target: BlockId,
    },
    Return(Option<JirExpr>),
    ThrowNew {
        exception_class: String,
        message: Option<String>,
    },
    Rethrow(JirExpr),
}

impl JirTerminator {
    /// Normal successors in branch order, including duplicate switch targets.
    /// For switches the default is always last.
    pub(crate) fn targets(&self) -> Vec<BlockId> {
        match self {
            JirTerminator::Goto(t) => vec![*t],
            JirTerminator::CondBranch {
                true_target,
                false_target,
                ..
            } => vec![*true_target, *false_target],
            JirTerminator::TableSwitch {
                targets,
                default_target,
                ..
            } => {
                let mut out = Vec::with_capacity(targets.len() + 1);
                out.extend_from_slice(targets);
                out.push(*default_target);
                out
            }
            JirTerminator::LookupSwitch {
                cases,
                default_target,
                ..
            } => {
                let mut out = Vec::with_capacity(cases.len() + 1);
                for &(_, t) in cases {
                    out.push(t);
                }
                out.push(*default_target);
                out
            }
            JirTerminator::Return(_)
            | JirTerminator::ThrowNew { .. }
            | JirTerminator::Rethrow(_) => Vec::new(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JirLoopInfo {
    header: BlockId,
    latches: Vec<BlockId>,
    body: Vec<BlockId>,
    exits: Vec<BlockId>,
    depth: u32,
}

impl JirLoopInfo {
    pub fn new(
        header: BlockId,
        latches: Vec<BlockId>,
        body: Vec<BlockId>,
        exits: Vec<BlockId>,
        depth: u32,
    ) -> Self {
        Self {
            header,
            latches,
            body,
            exits,
            depth,
        }
    }

    pub fn get_header(&self) -> BlockId {
        self.header
    }

    pub fn get_latches(&self) -> &[BlockId] {
        &self.latches
    }

    pub fn get_body(&self) -> &[BlockId] {
        &self.body
    }

    pub fn get_exits(&self) -> &[BlockId] {
        &self.exits
    }

    pub fn get_depth(&self) -> u32 {
        self.depth
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct JirExceptionHandler {
    try_block: BlockId,
    handler_block: BlockId,
    catch_type: Option<String>,
}

impl JirExceptionHandler {
    pub fn new(try_block: BlockId, handler_block: BlockId, catch_type: Option<String>) -> Self {
        Self {
            try_block,
            handler_block,
            catch_type,
        }
    }

    pub fn get_try_block(&self) -> BlockId {
        self.try_block
    }

    pub fn get_handler_block(&self) -> BlockId {
        self.handler_block
    }

    pub fn get_catch_type(&self) -> Option<&str> {
        self.catch_type.as_deref()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JirBlock {
    id: BlockId,
    source_va: u64,
    stmts: Vec<JirStmt>,
    terminator: JirTerminator,
    exception_catch_local: Option<LocalId>,
}

impl JirBlock {
    pub fn new(
        id: BlockId,
        source_va: u64,
        stmts: Vec<JirStmt>,
        terminator: JirTerminator,
    ) -> Self {
        Self {
            id,
            source_va,
            stmts,
            terminator,
            exception_catch_local: None,
        }
    }

    pub fn with_exception_catch(mut self, local: Option<LocalId>) -> Self {
        self.exception_catch_local = local;
        self
    }

    pub fn set_id(&mut self, id: BlockId) {
        self.id = id;
    }

    pub fn get_id(&self) -> BlockId {
        self.id
    }

    pub fn get_source_va(&self) -> u64 {
        self.source_va
    }

    pub fn get_stmts(&self) -> &[JirStmt] {
        &self.stmts
    }

    pub fn get_stmts_mut(&mut self) -> &mut Vec<JirStmt> {
        &mut self.stmts
    }

    pub fn get_terminator(&self) -> &JirTerminator {
        &self.terminator
    }

    pub fn set_terminator(&mut self, term: JirTerminator) {
        self.terminator = term;
    }

    pub fn get_exception_catch_local(&self) -> Option<LocalId> {
        self.exception_catch_local
    }

    pub fn set_exception_catch_local(&mut self, local: Option<LocalId>) {
        self.exception_catch_local = local;
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JirMethod {
    name: String,
    signature: MethodSignature,
    access_flags: u16,
    source_va: u64,
    locals: Vec<JirLocal>,
    blocks: Vec<JirBlock>,
    exception_handlers: Vec<JirExceptionHandler>,
    loops: Vec<JirLoopInfo>,
    needs_jdk_bridge: bool,
}

impl JirMethod {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        name: String,
        signature: MethodSignature,
        access_flags: u16,
        source_va: u64,
        locals: Vec<JirLocal>,
        blocks: Vec<JirBlock>,
        exception_handlers: Vec<JirExceptionHandler>,
        needs_jdk_bridge: bool,
    ) -> Self {
        Self {
            name,
            signature,
            access_flags,
            source_va,
            locals,
            blocks,
            exception_handlers,
            loops: Vec::new(),
            needs_jdk_bridge,
        }
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_signature(&self) -> &MethodSignature {
        &self.signature
    }

    pub fn get_access_flags(&self) -> u16 {
        self.access_flags
    }

    pub fn set_access_flags(&mut self, access_flags: u16) {
        self.access_flags = access_flags;
    }

    pub fn get_source_va(&self) -> u64 {
        self.source_va
    }

    pub fn get_locals(&self) -> &[JirLocal] {
        &self.locals
    }

    pub fn get_locals_mut(&mut self) -> &mut Vec<JirLocal> {
        &mut self.locals
    }

    pub fn get_blocks(&self) -> &[JirBlock] {
        &self.blocks
    }

    pub fn get_blocks_mut(&mut self) -> &mut Vec<JirBlock> {
        &mut self.blocks
    }

    pub fn get_exception_handlers(&self) -> &[JirExceptionHandler] {
        &self.exception_handlers
    }

    pub fn get_exception_handlers_mut(&mut self) -> &mut Vec<JirExceptionHandler> {
        &mut self.exception_handlers
    }

    pub fn get_loops(&self) -> &[JirLoopInfo] {
        &self.loops
    }

    pub fn set_loops(&mut self, loops: Vec<JirLoopInfo>) {
        self.loops = loops;
    }

    pub fn needs_jdk_bridge(&self) -> bool {
        self.needs_jdk_bridge
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JirClass {
    internal_name: String,
    super_name: String,
    interfaces: Vec<String>,
    source_file: Option<String>,
    access_flags: u16,
    fields: Vec<FieldSpec>,
    methods: Vec<JirMethod>,
    // Some means the direct superclass has no accessible no-argument
    // constructor. These are the actual forwarding signatures used by new.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    super_constructors: Option<Vec<MethodSignature>>,
}

impl JirClass {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        internal_name: String,
        super_name: String,
        interfaces: Vec<String>,
        source_file: Option<String>,
        access_flags: u16,
        fields: Vec<FieldSpec>,
        methods: Vec<JirMethod>,
    ) -> Self {
        Self {
            internal_name,
            super_name,
            interfaces,
            source_file,
            access_flags,
            fields,
            methods,
            super_constructors: None,
        }
    }

    pub fn get_internal_name(&self) -> &str {
        &self.internal_name
    }

    pub fn get_super_name(&self) -> &str {
        &self.super_name
    }

    pub fn get_super_constructors(&self) -> Option<&[MethodSignature]> {
        self.super_constructors.as_deref()
    }

    pub fn set_super_constructors(&mut self, signatures: Vec<MethodSignature>) {
        self.super_constructors = Some(signatures);
    }

    pub fn get_interfaces(&self) -> &[String] {
        &self.interfaces
    }

    pub fn get_source_file(&self) -> Option<&str> {
        self.source_file.as_deref()
    }

    pub fn get_access_flags(&self) -> u16 {
        self.access_flags
    }

    pub fn set_access_flags(&mut self, access_flags: u16) {
        self.access_flags = access_flags;
    }

    pub fn get_fields(&self) -> &[FieldSpec] {
        &self.fields
    }

    pub fn get_fields_mut(&mut self) -> &mut Vec<FieldSpec> {
        &mut self.fields
    }

    pub fn get_methods(&self) -> &[JirMethod] {
        &self.methods
    }

    pub fn get_methods_mut(&mut self) -> &mut Vec<JirMethod> {
        &mut self.methods
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LiftDiagnostic {
    method: String,
    va: u64,
    severity: String,
    message: String,
}

impl LiftDiagnostic {
    pub fn new(method: String, va: u64, severity: String, message: String) -> Self {
        Self {
            method,
            va,
            severity,
            message,
        }
    }

    pub fn get_method(&self) -> &str {
        &self.method
    }

    pub fn get_va(&self) -> u64 {
        self.va
    }

    pub fn get_severity(&self) -> &str {
        &self.severity
    }

    pub fn get_message(&self) -> &str {
        &self.message
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EmbeddedResource {
    path: String,
    bytes: Vec<u8>,
}

impl EmbeddedResource {
    pub fn new(path: String, bytes: Vec<u8>) -> Self {
        Self { path, bytes }
    }

    pub fn get_path(&self) -> &str {
        &self.path
    }

    pub fn get_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JirModule {
    classfile_major_version: u16,
    main_class: Option<String>,
    classes: Vec<JirClass>,
    resources: Vec<EmbeddedResource>,
    needs_jdk_bridge: bool,
    diagnostics: Vec<LiftDiagnostic>,
    #[serde(default)]
    class_hierarchy: HashMap<String, (Option<String>, Vec<String>)>,
}

impl JirModule {
    pub fn new(
        classfile_major_version: u16,
        main_class: Option<String>,
        classes: Vec<JirClass>,
        resources: Vec<EmbeddedResource>,
        needs_jdk_bridge: bool,
        diagnostics: Vec<LiftDiagnostic>,
    ) -> Self {
        Self {
            classfile_major_version,
            main_class,
            classes,
            resources,
            needs_jdk_bridge,
            diagnostics,
            class_hierarchy: HashMap::new(),
        }
    }

    pub fn with_class_hierarchy(
        mut self,
        class_hierarchy: HashMap<String, (Option<String>, Vec<String>)>,
    ) -> Self {
        self.class_hierarchy = class_hierarchy;
        self
    }

    pub fn get_classfile_major_version(&self) -> u16 {
        self.classfile_major_version
    }

    pub fn get_main_class(&self) -> Option<&str> {
        self.main_class.as_deref()
    }

    pub fn get_classes(&self) -> &[JirClass] {
        &self.classes
    }

    pub fn get_resources(&self) -> &[EmbeddedResource] {
        &self.resources
    }

    pub fn needs_jdk_bridge(&self) -> bool {
        self.needs_jdk_bridge
    }

    pub fn get_diagnostics(&self) -> &[LiftDiagnostic] {
        &self.diagnostics
    }

    pub fn get_class_hierarchy(&self) -> &HashMap<String, (Option<String>, Vec<String>)> {
        &self.class_hierarchy
    }
}
