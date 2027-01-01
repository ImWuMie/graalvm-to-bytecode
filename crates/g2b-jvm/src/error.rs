use thiserror::Error;

pub type JvmResult<T> = Result<T, JvmError>;

#[derive(Debug, Error)]
pub enum JvmError {
    #[error("io error: {0}")]
    Io(#[from] std::io::Error),
    #[error("zip error: {0}")]
    Zip(#[from] zip::result::ZipError),
    #[error("classfile emit error: {0}")]
    Emit(String),
    #[error("bytecode verification failed in {class_name}: {reason}")]
    Verification { class_name: String, reason: String },
}
