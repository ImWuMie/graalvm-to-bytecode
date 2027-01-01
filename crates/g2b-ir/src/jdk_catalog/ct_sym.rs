use std::env;
use std::fs::File;
use std::io::{BufReader, Read, Seek};
use std::path::{Path, PathBuf};

use noak::descriptor::{BaseType, MethodDescriptor, TypeDescriptor};
use noak::error::DecodeError;
use noak::reader::Class;
use noak::reader::attributes::InnerClasses;
use noak::{AccessFlags, MStr};
use zip::ZipArchive;

use super::{JdkClass, JdkMethodSig, JdkSymbols};
use crate::{IrError, IrResult, JavaType};

#[cfg(test)]
mod tests;

fn java_type(ty: TypeDescriptor<'_>) -> JavaType {
    let base = match ty.base {
        BaseType::Boolean => JavaType::Boolean,
        BaseType::Byte => JavaType::Byte,
        BaseType::Short => JavaType::Short,
        BaseType::Integer => JavaType::Int,
        BaseType::Long => JavaType::Long,
        BaseType::Float => JavaType::Float,
        BaseType::Double => JavaType::Double,
        BaseType::Char => JavaType::Char,
        BaseType::Object(name) => JavaType::Object(name.display().to_string()),
    };
    (0..ty.dimensions).fold(base, |ty, _| JavaType::Array(Box::new(ty)))
}

pub(super) fn parse_descriptor(desc: &MStr) -> Result<(Vec<JavaType>, JavaType), DecodeError> {
    let method = MethodDescriptor::parse(desc)?;
    Ok((
        method.parameters().map(java_type).collect(),
        method.return_type().map_or(JavaType::Void, java_type),
    ))
}

fn find_ct_sym() -> Option<PathBuf> {
    if let Some(path) = env::var_os("G2B_CT_SYM") {
        return Some(path.into());
    }
    if let Some(home) = env::var_os("JAVA_HOME") {
        let path = PathBuf::from(home).join("lib/ct.sym");
        if path.is_file() {
            return Some(path);
        }
    }
    let path = env::var_os("PATH")?;
    for bin in env::split_paths(&path) {
        for command in ["javac", "java"] {
            let exe = bin.join(format!("{command}{}", env::consts::EXE_SUFFIX));
            if let Ok(exe) = exe.canonicalize()
                && let Some(home) = exe.parent().and_then(Path::parent)
            {
                let path = home.join("lib/ct.sym");
                if path.is_file() {
                    return Some(path);
                }
            }
        }
    }
    None
}

// A directory such as "89AB" shares the same signature between four Java
// releases. The classfile version inside a .sig belongs to the producing JDK.
fn releases(name: &str) -> Option<&str> {
    let (versions, path) = name.split_once('/')?;
    if !versions
        .bytes()
        .all(|b| b.is_ascii_digit() || b.is_ascii_uppercase())
        || !path.ends_with(".sig")
        || matches!(
            path.rsplit('/').next()?,
            "module-info.sig" | "package-info.sig"
        )
    {
        return None;
    }
    Some(versions)
}

impl JdkSymbols {
    pub(crate) fn load(path: Option<&Path>, target_java: u16) -> IrResult<Self> {
        let path = path
            .map(Path::to_path_buf)
            .or_else(find_ct_sym)
            .ok_or_else(|| {
                IrError::Build(
                    "JDK lib/ct.sym not found; specify --ct-sym, G2B_CT_SYM or JAVA_HOME".into(),
                )
            })?;
        Self::from_ct_sym(path, target_java)
    }

    /// Load the newest release with class signatures at or below target_java.
    /// Older JDKs may only have a system-modules marker for their own release.
    pub fn from_ct_sym(path: impl AsRef<Path>, target_java: u16) -> IrResult<Self> {
        let path = path.as_ref();
        let file = File::open(path).map_err(|err| {
            IrError::Build(format!("cannot open ct.sym {}: {err}", path.display()))
        })?;
        let mut symbols = Self::read_archive(BufReader::new(file), target_java).map_err(|err| {
            IrError::Build(format!("cannot read ct.sym {}: {err}", path.display()))
        })?;
        symbols.jmods_dir = path
            .canonicalize()
            .ok()
            .and_then(|p| Some(p.parent()?.parent()?.join("jmods")))
            .filter(|dir| dir.is_dir());
        Ok(symbols)
    }

    fn read_archive(reader: impl Read + Seek, target_java: u16) -> Result<Self, String> {
        let mut zip = ZipArchive::new(reader).map_err(|err| err.to_string())?;
        let release = zip
            .file_names()
            .filter_map(releases)
            .flat_map(str::chars)
            .filter_map(|c| c.to_digit(36))
            .filter(|&v| v <= u32::from(target_java))
            .max()
            .ok_or_else(|| format!("no class signatures for Java {target_java} or earlier"))?;
        let code = char::from_digit(release, 36).unwrap().to_ascii_uppercase();
        let entries: Vec<_> = zip
            .file_names()
            .filter(|name| releases(name).is_some_and(|versions| versions.contains(code)))
            .map(str::to_owned)
            .collect();
        let mut symbols = Self {
            release: release as u16,
            ..Self::default()
        };
        let mut bytes = Vec::new();
        for name in entries {
            let entry = zip.by_name(&name).map_err(|err| format!("{name}: {err}"))?;
            bytes.clear();
            // Signature stubs have no method bodies. Bound decompression even
            // when an input archive lies about the uncompressed entry size.
            const MAX_SIG: u64 = 16 * 1024 * 1024;
            entry
                .take(MAX_SIG + 1)
                .read_to_end(&mut bytes)
                .map_err(|err| format!("{name}: {err}"))?;
            if bytes.len() as u64 > MAX_SIG {
                return Err(format!("{name}: signature too large"));
            }
            let class = Class::new(&bytes).map_err(|err| format!("{name}: {err}"))?;
            if class.buffer_size() != bytes.len() {
                return Err(format!("{name}: trailing data in class signature"));
            }
            let (owner, info) = JdkClass::parse(class).map_err(|err| format!("{name}: {err}"))?;
            if info.is_public {
                let simple = owner.rsplit('/').next().unwrap();
                symbols
                    .simple_names
                    .entry(simple.to_owned())
                    .and_modify(|entry| *entry = None)
                    .or_insert_with(|| Some(owner.clone()));
            }
            if symbols.classes.insert(owner.clone(), info).is_some() {
                return Err(format!(
                    "{name}: duplicate signature for {owner} in Java {release}"
                ));
            }
        }
        Ok(symbols)
    }
}

impl JdkClass {
    fn parse(class: Class<'_>) -> Result<(String, Self), DecodeError> {
        let pool = class.pool();
        let owner = pool
            .retrieve(class.this_class())?
            .name
            .display()
            .to_string();
        let is_interface = class.access_flags().contains(AccessFlags::INTERFACE);
        // A protected member class can have ACC_PUBLIC in its class header.
        // InnerClasses carries the access flags of the actual declaration.
        let mut is_public = class.access_flags().contains(AccessFlags::PUBLIC);
        if is_public
            && owner.contains('$')
            && let Some(inner) = class.attributes().find_attribute::<InnerClasses>(pool)?
        {
            for entry in inner.classes() {
                let entry = entry?;
                if entry.inner_class() == class.this_class() {
                    is_public = entry.inner_access_flags().contains(AccessFlags::PUBLIC);
                    break;
                }
            }
        }
        let mut can_extend = !class.access_flags().contains(AccessFlags::FINAL);
        for attr in class.attributes() {
            if pool.retrieve(attr?.name())?.as_bytes() == b"PermittedSubclasses" {
                can_extend = false;
            }
        }
        let mut info = Self {
            is_public,
            is_interface,
            is_abstract: class.access_flags().contains(AccessFlags::ABSTRACT),
            can_extend,
            super_class: class
                .super_class()
                .map(|idx| pool.retrieve(idx))
                .transpose()?
                .map(|c| c.name.display().to_string()),
            ..Self::default()
        };
        for interface in class.interfaces() {
            info.interfaces
                .push(pool.retrieve(interface?)?.name.display().to_string());
        }
        // Public members of a hidden superclass can be inherited by a public class.
        for method in class.methods() {
            let method = method?;
            let flags = method.access_flags();
            if !flags.intersects(AccessFlags::PUBLIC | AccessFlags::PROTECTED)
                || flags.intersects(AccessFlags::BRIDGE | AccessFlags::SYNTHETIC)
            {
                continue;
            }
            let name = pool.retrieve(method.name())?.display().to_string();
            let protected = flags.contains(AccessFlags::PROTECTED);
            if name == "<clinit>"
                || (name == "<init>" && !info.is_public)
                || (protected && name != "<init>")
            {
                continue;
            }
            let desc = pool.retrieve(method.descriptor())?;
            let (params, return_type) = parse_descriptor(desc)?;
            let signature = JdkMethodSig {
                owner: owner.clone(),
                name,
                descriptor: desc.display().to_string(),
                params,
                return_type,
                is_static: flags.contains(AccessFlags::STATIC),
                is_final: flags.contains(AccessFlags::FINAL),
                is_interface,
            };
            if protected {
                info.protected_ctors.push(signature);
            } else {
                info.methods
                    .entry(signature.name.clone())
                    .or_default()
                    .push(signature);
            }
        }
        for methods in info.methods.values_mut() {
            methods.sort_unstable_by(|a, b| a.descriptor.cmp(&b.descriptor));
        }
        Ok((owner, info))
    }
}
