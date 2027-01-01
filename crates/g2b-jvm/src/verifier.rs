use serde::{Deserialize, Serialize};

use crate::{EmittedClass, JvmError, JvmResult};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationSummary {
    class_count: usize,
    method_count: usize,
    major_version: u16,
}

impl VerificationSummary {
    pub fn new(class_count: usize, method_count: usize, major_version: u16) -> Self {
        Self {
            class_count,
            method_count,
            major_version,
        }
    }

    pub fn get_class_count(&self) -> usize {
        self.class_count
    }

    pub fn get_method_count(&self) -> usize {
        self.method_count
    }

    pub fn get_major_version(&self) -> u16 {
        self.major_version
    }
}

pub struct StaticClassVerifier;

impl StaticClassVerifier {
    pub fn verify_all(classes: &[EmittedClass]) -> JvmResult<VerificationSummary> {
        let mut total_methods = 0usize;
        let mut major = 0u16;
        for cls in classes {
            let (m, count) = Self::verify_one(cls.get_internal_name(), cls.get_bytes())?;
            major = m;
            total_methods += count;
        }
        Ok(VerificationSummary::new(
            classes.len(),
            total_methods,
            major,
        ))
    }

    pub fn verify_one(class_name: &str, bytes: &[u8]) -> JvmResult<(u16, usize)> {
        let mut cur = 0usize;
        let magic = Self::read_u32(class_name, bytes, &mut cur)?;
        if magic != 0xCAFEBABE {
            return Err(JvmError::Verification {
                class_name: class_name.to_string(),
                reason: format!("bad magic 0x{magic:08x}"),
            });
        }
        let _minor = Self::read_u16(class_name, bytes, &mut cur)?;
        let major = Self::read_u16(class_name, bytes, &mut cur)?;
        let cp_count = Self::read_u16(class_name, bytes, &mut cur)? as usize;

        let mut i = 1usize;
        while i < cp_count {
            let tag = Self::read_u8(class_name, bytes, &mut cur)?;
            match tag {
                1 => {
                    let len = Self::read_u16(class_name, bytes, &mut cur)? as usize;
                    Self::skip(class_name, bytes, &mut cur, len)?;
                }
                3 | 4 | 9 | 10 | 11 | 12 | 18 => Self::skip(class_name, bytes, &mut cur, 4)?,
                5 | 6 => {
                    Self::skip(class_name, bytes, &mut cur, 8)?;
                    i += 1;
                }
                7 | 8 | 16 => Self::skip(class_name, bytes, &mut cur, 2)?,
                15 => Self::skip(class_name, bytes, &mut cur, 3)?,
                _ => {
                    return Err(JvmError::Verification {
                        class_name: class_name.to_string(),
                        reason: format!("unknown constant pool tag {tag}"),
                    });
                }
            }
            i += 1;
        }

        Self::skip(class_name, bytes, &mut cur, 6)?;
        let ifaces = Self::read_u16(class_name, bytes, &mut cur)? as usize;
        Self::skip(class_name, bytes, &mut cur, ifaces * 2)?;

        let fields = Self::read_u16(class_name, bytes, &mut cur)? as usize;
        for _ in 0..fields {
            Self::skip(class_name, bytes, &mut cur, 6)?;
            let attrs = Self::read_u16(class_name, bytes, &mut cur)? as usize;
            for _ in 0..attrs {
                Self::skip(class_name, bytes, &mut cur, 2)?;
                let len = Self::read_u32(class_name, bytes, &mut cur)? as usize;
                Self::skip(class_name, bytes, &mut cur, len)?;
            }
        }

        let methods = Self::read_u16(class_name, bytes, &mut cur)? as usize;
        for _ in 0..methods {
            Self::skip(class_name, bytes, &mut cur, 6)?;
            let attrs = Self::read_u16(class_name, bytes, &mut cur)? as usize;
            for _ in 0..attrs {
                Self::skip(class_name, bytes, &mut cur, 2)?;
                let len = Self::read_u32(class_name, bytes, &mut cur)? as usize;
                Self::skip(class_name, bytes, &mut cur, len)?;
            }
        }

        let class_attrs = Self::read_u16(class_name, bytes, &mut cur)? as usize;
        for _ in 0..class_attrs {
            Self::skip(class_name, bytes, &mut cur, 2)?;
            let len = Self::read_u32(class_name, bytes, &mut cur)? as usize;
            Self::skip(class_name, bytes, &mut cur, len)?;
        }

        if cur != bytes.len() {
            return Err(JvmError::Verification {
                class_name: class_name.to_string(),
                reason: format!(
                    "trailing bytes in classfile: parsed {cur} of {}",
                    bytes.len()
                ),
            });
        }

        Ok((major, methods))
    }

    fn read_u8(cls: &str, buf: &[u8], cur: &mut usize) -> JvmResult<u8> {
        let b = *buf.get(*cur).ok_or_else(|| JvmError::Verification {
            class_name: cls.to_string(),
            reason: "unexpected EOF".to_string(),
        })?;
        *cur += 1;
        Ok(b)
    }

    fn read_u16(cls: &str, buf: &[u8], cur: &mut usize) -> JvmResult<u16> {
        let end = *cur + 2;
        if end > buf.len() {
            return Err(JvmError::Verification {
                class_name: cls.to_string(),
                reason: "unexpected EOF".to_string(),
            });
        }
        let val = u16::from_be_bytes([buf[*cur], buf[*cur + 1]]);
        *cur = end;
        Ok(val)
    }

    fn read_u32(cls: &str, buf: &[u8], cur: &mut usize) -> JvmResult<u32> {
        let end = *cur + 4;
        if end > buf.len() {
            return Err(JvmError::Verification {
                class_name: cls.to_string(),
                reason: "unexpected EOF".to_string(),
            });
        }
        let val = u32::from_be_bytes([buf[*cur], buf[*cur + 1], buf[*cur + 2], buf[*cur + 3]]);
        *cur = end;
        Ok(val)
    }

    fn skip(cls: &str, buf: &[u8], cur: &mut usize, n: usize) -> JvmResult<()> {
        let end = cur.saturating_add(n);
        if end > buf.len() {
            return Err(JvmError::Verification {
                class_name: cls.to_string(),
                reason: "unexpected EOF while skipping attribute".to_string(),
            });
        }
        *cur = end;
        Ok(())
    }
}
