use thiserror::Error;

pub type ArchResult<T> = Result<T, ArchError>;

#[derive(Debug, Error)]
pub enum ArchError {
    #[error("instruction decode failed at 0x{address:x}: {reason}")]
    Decode { address: u64, reason: String },
}
