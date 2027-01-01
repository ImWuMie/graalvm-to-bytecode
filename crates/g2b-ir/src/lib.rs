pub mod cfg;
pub mod error;
pub mod field_resolve;
pub mod jdk_catalog;
pub mod jir;
pub mod lambda;
pub mod lifter;
mod liveness;
pub mod opt;
pub mod outline;
pub mod parallel;
pub mod signature;
pub mod simplify;
pub mod stackify;
pub mod types;

pub use cfg::{ExtraTlabAlloc, JumpTableInfo, MachineBlock, MachineCfg, TlabAllocInfo};
pub use error::{IrError, IrResult};
pub use field_resolve::{FieldPrimEvidence, FieldResolvePass, FieldResolveStats, FieldSkeleton};
pub use jdk_catalog::{JdkApiCatalog, JdkMethodSig, JdkSymbols};
pub use jir::{
    BinaryOp, EmbeddedResource, InvokeKind, JirBlock, JirClass, JirCmp, JirExceptionHandler,
    JirExpr, JirLocal, JirLoopInfo, JirMethod, JirModule, JirStmt, JirTerminator,
    LambdaDesugarInfo, LiftDiagnostic, UnaryOp,
};
pub use lambda::LambdaDesugarPass;
pub use lifter::{ClassFilter, LiftOptions, ModuleLifter};
pub use opt::{JirOptimizePass, OptimizeStats};
pub use outline::MethodOutliner;
pub use signature::SignatureResolver;
pub use simplify::{CfgSimplifyPass, SimplifyStats};
pub use stackify::{StackifyPass, StackifyStats};
pub use types::{
    FieldSpec, JavaType, MethodSignature, StaticInitValue, SystemStream, sanitize_internal_name,
};
