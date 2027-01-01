use std::collections::HashMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use g2b_ir::{EmbeddedResource, JirModule};
use zip::write::SimpleFileOptions;
use zip::{CompressionMethod, ZipWriter};

use crate::emitter::{ClassFieldMap, ClassSuperMap};
use crate::{
    ClassEmitter, EmittedClass, JvmResult, StaticClassVerifier, SvmJdkBridgeEmitter,
    VerificationSummary,
};

pub struct JarPackager;

impl JarPackager {
    pub fn emit_module_to_jar(
        module: &JirModule,
        output_jar: impl AsRef<Path>,
    ) -> JvmResult<VerificationSummary> {
        let major = module.get_classfile_major_version();
        let mut super_by_name: ClassSuperMap = module.get_class_hierarchy().clone();
        for cls in module.get_classes() {
            super_by_name.insert(
                cls.get_internal_name().to_string(),
                (
                    Some(cls.get_super_name().to_string()),
                    cls.get_interfaces().to_vec(),
                ),
            );
        }
        let mut own_fields: ClassFieldMap = HashMap::new();
        for cls in module.get_classes() {
            let entry = own_fields
                .entry(cls.get_internal_name().to_string())
                .or_default();
            for f in cls.get_fields() {
                if !f.is_static() {
                    entry.insert(
                        f.get_svm_offset(),
                        (f.get_name().to_string(), f.get_java_type().clone()),
                    );
                }
            }
        }
        let mut field_map: ClassFieldMap = HashMap::with_capacity(own_fields.len());
        for cls in module.get_classes() {
            let cname = cls.get_internal_name().to_string();
            let mut merged = HashMap::new();
            let mut chain = Vec::new();
            let mut cur = Some(cname.as_str());
            let mut guard = 0usize;
            while let Some(c) = cur {
                guard += 1;
                if guard > 64 {
                    break;
                }
                chain.push(c);
                cur = super_by_name.get(c).and_then(|(sup, _)| sup.as_deref());
            }
            for anc in chain.into_iter().rev() {
                if let Some(fields) = own_fields.get(anc) {
                    for (&off, val) in fields {
                        merged.insert(off, val.clone());
                    }
                }
            }
            field_map.insert(cname, merged);
        }

        let classes = module.get_classes();
        let mut emitted = Self::emit_classes_parallel(classes, major, &field_map, &super_by_name)?;
        if module.needs_jdk_bridge() {
            emitted.push(SvmJdkBridgeEmitter::emit(major));
        }

        let summary = StaticClassVerifier::verify_all(&emitted)?;
        Self::write_jar(
            output_jar,
            module.get_main_class(),
            &emitted,
            module.get_resources(),
        )?;
        Ok(summary)
    }

    fn emit_classes_parallel(
        classes: &[g2b_ir::JirClass],
        major: u16,
        field_map: &ClassFieldMap,
        super_by_name: &ClassSuperMap,
    ) -> JvmResult<Vec<EmittedClass>> {
        let n = classes.len();
        let threads = if n < 8 {
            1
        } else {
            std::thread::available_parallelism()
                .map(|c| c.get())
                .unwrap_or(1)
                .min(n)
        };
        if threads <= 1 {
            let mut out = Vec::with_capacity(n);
            for cls in classes {
                out.push(ClassEmitter::emit_class_with_context(
                    cls,
                    major,
                    field_map,
                    super_by_name,
                )?);
            }
            return Ok(out);
        }

        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by(|&a, &b| {
            classes[b]
                .get_methods()
                .len()
                .cmp(&classes[a].get_methods().len())
                .then_with(|| a.cmp(&b))
        });
        let cursor = AtomicUsize::new(0);
        let chunks: Vec<JvmResult<Vec<(usize, EmittedClass)>>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for _ in 0..threads {
                let order_ref = &order;
                let cursor_ref = &cursor;
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let pos = cursor_ref.fetch_add(1, Ordering::Relaxed);
                        if pos >= n {
                            break;
                        }
                        let idx = order_ref[pos];
                        let ec = ClassEmitter::emit_class_with_context(
                            &classes[idx],
                            major,
                            field_map,
                            super_by_name,
                        )?;
                        local.push((idx, ec));
                    }
                    Ok(local)
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("emitter worker panicked"))
                .collect()
        });

        let mut slots: Vec<Option<EmittedClass>> = (0..n).map(|_| None).collect();
        for chunk in chunks {
            for (idx, ec) in chunk? {
                slots[idx] = Some(ec);
            }
        }
        Ok(slots.into_iter().map(|v| v.unwrap()).collect())
    }

    pub fn verify_jar(jar_path: impl AsRef<Path>) -> JvmResult<VerificationSummary> {
        let file = File::open(jar_path)?;
        let mut archive = zip::ZipArchive::new(file)?;
        let mut classes = Vec::new();
        for i in 0..archive.len() {
            let mut entry = archive.by_index(i)?;
            let name = entry.name().to_string();
            if let Some(stripped) = name.strip_suffix(".class") {
                let mut buf = Vec::new();
                std::io::Read::read_to_end(&mut entry, &mut buf)?;
                classes.push(EmittedClass::new(stripped.to_string(), buf));
            }
        }
        StaticClassVerifier::verify_all(&classes)
    }

    fn write_jar(
        output_jar: impl AsRef<Path>,
        main_class: Option<&str>,
        classes: &[EmittedClass],
        resources: &[EmbeddedResource],
    ) -> JvmResult<()> {
        if let Some(parent) = output_jar.as_ref().parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        let file = File::create(output_jar)?;
        let mut zip = ZipWriter::new(file);
        let opts = SimpleFileOptions::default()
            .compression_method(CompressionMethod::Deflated)
            .compression_level(Some(1));

        let mut manifest =
            String::from("Manifest-Version: 1.0\r\nCreated-By: graalvm-to-bytecode\r\n");
        if let Some(mc) = main_class {
            manifest.push_str(&format!("Main-Class: {mc}\r\n"));
        }
        zip.start_file("META-INF/MANIFEST.MF", opts)?;
        zip.write_all(manifest.as_bytes())?;

        for cls in classes {
            let entry_name = format!("{}.class", cls.get_internal_name());
            zip.start_file(entry_name, opts)?;
            zip.write_all(cls.get_bytes())?;
        }

        for res in resources {
            zip.start_file(res.get_path(), opts)?;
            zip.write_all(res.get_bytes())?;
        }

        zip.finish()?;
        Ok(())
    }
}
