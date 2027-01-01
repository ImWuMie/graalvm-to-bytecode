use thiserror::Error;

pub type SvmResult<T> = Result<T, SvmError>;

#[derive(Debug, Error)]
pub enum SvmError {
    #[error("binary image error: {0}")]
    Binary(#[from] g2b_binary::BinaryError),
    #[error("bootstrap failed: {0}")]
    Bootstrap(String),
    #[error("invalid heap offset: 0x{0:x}")]
    InvalidHeapOffset(usize),
    #[error("corrupt metadata: {0}")]
    CorruptMetadata(String),
}
