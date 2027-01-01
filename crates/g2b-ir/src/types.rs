use g2b_svm::HeapGraphValue;
use serde::{Deserialize, Serialize};

pub fn sanitize_internal_name(name: &str) -> String {
    let normalized = if let Some(pos) = name.find("$$Lambda/") {
        let prefix = name[..pos].replace('.', "/");
        let suffix = &name[pos + "$$Lambda/".len()..];
        format!("{prefix}$$Lambda_{suffix}")
    } else {
        name.replace('.', "/")
    };
    if let Some(alias) = jdk_type_alias(&normalized) {
        return alias.to_owned();
    }
    match normalized.as_str() {
        s if s.starts_with("com/oracle/svm/")
            || s.starts_with("com/oracle/graal/")
            || s.starts_with("jdk/internal/")
            || s.starts_with("sun/") =>
        {
            "java/lang/Object".to_string()
        }
        _ => normalized,
    }
}

// Native Image exposes private implementation types in place of the public
// receivers. Their API declarations are looked up in the selected ct.sym.
fn jdk_type_alias(internal: &str) -> Option<&'static str> {
    match internal {
        "java/util/ArrayList$Itr"
        | "java/util/HashMap$KeyIterator"
        | "java/util/HashMap$ValueIterator"
        | "java/util/HashMap$EntryIterator"
        | "java/util/HashMap$HashIterator" => Some("java/util/Iterator"),
        "java/util/HashMap$Node" | "java/util/HashMap$TreeNode" => Some("java/util/Map$Entry"),
        "java/util/HashMap$KeySet" | "java/util/HashMap$EntrySet" => Some("java/util/Set"),
        "java/util/HashMap$Values" => Some("java/util/Collection"),
        "java/lang/AbstractStringBuilder" => Some("java/lang/StringBuilder"),
        "java/util/Collections$3"
        | "java/util/Collections$EmptyEnumeration"
        | "java/util/Vector$1"
        | "java/util/Hashtable$Enumerator" => Some("java/util/Enumeration"),
        _ => None,
    }
}

pub(crate) fn jdk_call_alias(internal: &str) -> Option<&'static str> {
    match internal {
        "java/util/Arrays$ArrayList" | "java/util/Collections$UnmodifiableRandomAccessList" => {
            Some("java/util/List")
        }
        "sun/awt/windows/WToolkit" | "sun/awt/SunToolkit" => Some("java/awt/Toolkit"),
        _ => jdk_type_alias(internal),
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum JavaType {
    Void,
    Boolean,
    Byte,
    Short,
    Char,
    Int,
    Long,
    Float,
    Double,
    Object(String),
    Array(Box<JavaType>),
    Null,
    Unknown,
}

impl JavaType {
    pub fn from_hub_name(name: &str) -> Self {
        match name {
            "void" => JavaType::Void,
            "boolean" => JavaType::Boolean,
            "byte" => JavaType::Byte,
            "short" => JavaType::Short,
            "char" => JavaType::Char,
            "int" => JavaType::Int,
            "long" => JavaType::Long,
            "float" => JavaType::Float,
            "double" => JavaType::Double,
            s if s.starts_with('[') => Self::from_descriptor(s),
            s => JavaType::Object(sanitize_internal_name(s)),
        }
    }

    pub fn from_descriptor(desc: &str) -> Self {
        let bytes = desc.as_bytes();
        if bytes.is_empty() {
            return JavaType::Unknown;
        }
        match bytes[0] {
            b'V' => JavaType::Void,
            b'Z' => JavaType::Boolean,
            b'B' => JavaType::Byte,
            b'S' => JavaType::Short,
            b'C' => JavaType::Char,
            b'I' => JavaType::Int,
            b'J' => JavaType::Long,
            b'F' => JavaType::Float,
            b'D' => JavaType::Double,
            b'[' => JavaType::Array(Box::new(Self::from_descriptor(&desc[1..]))),
            b'L' => {
                let inner = desc
                    .strip_prefix('L')
                    .unwrap_or(desc)
                    .strip_suffix(';')
                    .unwrap_or(desc);
                JavaType::Object(sanitize_internal_name(inner))
            }
            _ => JavaType::Object(sanitize_internal_name(desc)),
        }
    }

    pub fn get_descriptor(&self) -> String {
        match self {
            JavaType::Void => "V".to_string(),
            JavaType::Boolean => "Z".to_string(),
            JavaType::Byte => "B".to_string(),
            JavaType::Short => "S".to_string(),
            JavaType::Char => "C".to_string(),
            JavaType::Int => "I".to_string(),
            JavaType::Long => "J".to_string(),
            JavaType::Float => "F".to_string(),
            JavaType::Double => "D".to_string(),
            JavaType::Object(cls) => format!("L{cls};"),
            JavaType::Array(elem) => format!("[{}", elem.get_descriptor()),
            JavaType::Null | JavaType::Unknown => "Ljava/lang/Object;".to_string(),
        }
    }

    pub fn get_internal_name(&self) -> String {
        match self {
            JavaType::Object(cls) => cls.clone(),
            JavaType::Array(_) => self.get_descriptor(),
            _ => "java/lang/Object".to_string(),
        }
    }

    pub fn is_reference(&self) -> bool {
        matches!(
            self,
            JavaType::Object(_) | JavaType::Array(_) | JavaType::Null
        )
    }

    pub fn is_int_like(&self) -> bool {
        matches!(
            self,
            JavaType::Boolean | JavaType::Byte | JavaType::Short | JavaType::Char | JavaType::Int
        )
    }

    pub fn is_wide(&self) -> bool {
        matches!(self, JavaType::Long | JavaType::Double)
    }

    pub fn get_slot_size(&self) -> u16 {
        if self.is_wide() { 2 } else { 1 }
    }

    pub fn merge(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        match (self, other) {
            (JavaType::Unknown, x) | (x, JavaType::Unknown) => x.clone(),
            (JavaType::Null, x) | (x, JavaType::Null) if x.is_reference() => x.clone(),
            (a, b) if a.is_int_like() && b.is_int_like() => JavaType::Int,
            (JavaType::Object(_), JavaType::Object(_))
            | (JavaType::Array(_), JavaType::Array(_))
            | (JavaType::Object(_), JavaType::Array(_))
            | (JavaType::Array(_), JavaType::Object(_)) => {
                JavaType::Object("java/lang/Object".to_string())
            }
            _ => JavaType::Unknown,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MethodSignature {
    params: Vec<JavaType>,
    return_type: JavaType,
    is_static: bool,
}

impl MethodSignature {
    pub fn new(params: Vec<JavaType>, return_type: JavaType, is_static: bool) -> Self {
        Self {
            params,
            return_type,
            is_static,
        }
    }

    pub fn get_descriptor(&self) -> String {
        let mut s = String::from("(");
        for p in &self.params {
            s.push_str(&p.get_descriptor());
        }
        s.push(')');
        s.push_str(&self.return_type.get_descriptor());
        s
    }

    pub fn get_params(&self) -> &[JavaType] {
        &self.params
    }

    pub fn get_return_type(&self) -> &JavaType {
        &self.return_type
    }

    pub fn is_static(&self) -> bool {
        self.is_static
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SystemStream {
    Out,
    Err,
}

impl SystemStream {
    pub fn field_name(self) -> &'static str {
        match self {
            Self::Out => "out",
            Self::Err => "err",
        }
    }

    pub(crate) fn setter_name(self) -> &'static str {
        match self {
            Self::Out => "setOut",
            Self::Err => "setErr",
        }
    }

    pub fn java_type(self) -> JavaType {
        JavaType::Object("java/io/PrintStream".into())
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum StaticInitValue {
    Int(i32),
    Long(i64),
    Float(f32),
    Double(f64),
    String(String),
    IntArray(Vec<i32>),
    ByteArray(Vec<u8>),
    Hydrated(HeapGraphValue),
    SystemStream(SystemStream),
    Null,
    HeapBlob {
        resource_name: String,
        elem_type: JavaType,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FieldSpec {
    name: String,
    java_type: JavaType,
    is_static: bool,
    access_flags: u16,
    svm_offset: usize,
    init_value: Option<StaticInitValue>,
}

impl FieldSpec {
    pub fn new(
        name: String,
        java_type: JavaType,
        is_static: bool,
        access_flags: u16,
        svm_offset: usize,
        init_value: Option<StaticInitValue>,
    ) -> Self {
        Self {
            name,
            java_type,
            is_static,
            access_flags,
            svm_offset,
            init_value,
        }
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_java_type(&self) -> &JavaType {
        &self.java_type
    }

    pub fn is_static(&self) -> bool {
        self.is_static
    }

    pub fn get_access_flags(&self) -> u16 {
        self.access_flags
    }

    pub fn get_svm_offset(&self) -> usize {
        self.svm_offset
    }

    pub fn get_init_value(&self) -> Option<&StaticInitValue> {
        self.init_value.as_ref()
    }
}
