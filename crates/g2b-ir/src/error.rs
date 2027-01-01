use thiserror::Error;

pub type IrResult<T> = Result<T, IrError>;

#[derive(Debug, Error)]
pub enum IrError {
    #[error("binary error: {0}")]
    Binary(#[from] g2b_binary::BinaryError),
    #[error("architecture decode error: {0}")]
    Arch(#[from] g2b_arch::ArchError),
    #[error("svm error: {0}")]
    Svm(#[from] g2b_svm::SvmError),
    #[error("strict lifting failure in {method} at 0x{va:x}: {reason}")]
    StrictLift {
        method: String,
        va: u64,
        reason: String,
    },
    #[error("ir construction error: {0}")]
    Build(String),
}
