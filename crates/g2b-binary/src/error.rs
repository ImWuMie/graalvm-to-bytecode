use thiserror::Error;

pub type BinaryResult<T> = Result<T, BinaryError>;

#[derive(Debug, Error)]
pub enum BinaryError {
    #[error("failed to read binary file: {0}")]
    Io(#[from] std::io::Error),
    #[error("failed to parse object file: {0}")]
    Parse(String),
    #[error("unsupported binary format or architecture: {0}")]
    Unsupported(String),
    #[error("section not found: {0}")]
    SectionNotFound(String),
    #[error("invalid virtual address: 0x{0:x}")]
    InvalidAddress(u64),
}
