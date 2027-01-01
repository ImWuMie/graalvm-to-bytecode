use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum PoolKey {
    Utf8(String),
    Integer(i32),
    Float(u32),
    Long(i64),
    Double(u64),
    Class(u16),
    String(u16),
    Fieldref(u16, u16),
    Methodref(u16, u16),
    InterfaceMethodref(u16, u16),
    NameAndType(u16, u16),
    MethodHandle(u8, u16),
    MethodType(u16),
    InvokeDynamic(u16, u16),
}

#[derive(Debug, Clone)]
enum PoolEntry {
    Utf8(Vec<u8>),
    Integer(i32),
    Float(u32),
    Long(i64),
    Double(u64),
    Class(u16),
    String(u16),
    Fieldref(u16, u16),
    Methodref(u16, u16),
    InterfaceMethodref(u16, u16),
    NameAndType(u16, u16),
    MethodHandle(u8, u16),
    MethodType(u16),
    InvokeDynamic(u16, u16),
    Placeholder,
}

pub struct ConstantPool {
    entries: Vec<PoolEntry>,
    index: HashMap<PoolKey, u16>,
}

impl ConstantPool {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            index: HashMap::new(),
        }
    }

    pub fn add_utf8(&mut self, value: &str) -> u16 {
        let key = PoolKey::Utf8(value.to_string());
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        let encoded = Self::encode_modified_utf8(value);
        self.push_entry(key, PoolEntry::Utf8(encoded), false)
    }

    pub fn add_integer(&mut self, value: i32) -> u16 {
        let key = PoolKey::Integer(value);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::Integer(value), false)
    }

    pub fn add_float(&mut self, value: f32) -> u16 {
        let bits = value.to_bits();
        let key = PoolKey::Float(bits);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::Float(bits), false)
    }

    pub fn add_long(&mut self, value: i64) -> u16 {
        let key = PoolKey::Long(value);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::Long(value), true)
    }

    pub fn add_double(&mut self, value: f64) -> u16 {
        let bits = value.to_bits();
        let key = PoolKey::Double(bits);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::Double(bits), true)
    }

    pub fn add_class(&mut self, internal_name: &str) -> u16 {
        let name_idx = self.add_utf8(internal_name);
        let key = PoolKey::Class(name_idx);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::Class(name_idx), false)
    }

    pub fn add_string(&mut self, value: &str) -> u16 {
        let utf8_idx = self.add_utf8(value);
        let key = PoolKey::String(utf8_idx);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::String(utf8_idx), false)
    }

    pub fn add_name_and_type(&mut self, name: &str, descriptor: &str) -> u16 {
        let name_idx = self.add_utf8(name);
        let desc_idx = self.add_utf8(descriptor);
        let key = PoolKey::NameAndType(name_idx, desc_idx);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::NameAndType(name_idx, desc_idx), false)
    }

    pub fn add_fieldref(&mut self, owner: &str, name: &str, descriptor: &str) -> u16 {
        let class_idx = self.add_class(owner);
        let nat_idx = self.add_name_and_type(name, descriptor);
        let key = PoolKey::Fieldref(class_idx, nat_idx);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::Fieldref(class_idx, nat_idx), false)
    }

    pub fn add_methodref(&mut self, owner: &str, name: &str, descriptor: &str) -> u16 {
        let class_idx = self.add_class(owner);
        let nat_idx = self.add_name_and_type(name, descriptor);
        let key = PoolKey::Methodref(class_idx, nat_idx);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::Methodref(class_idx, nat_idx), false)
    }

    pub fn add_interface_methodref(&mut self, owner: &str, name: &str, descriptor: &str) -> u16 {
        let class_idx = self.add_class(owner);
        let nat_idx = self.add_name_and_type(name, descriptor);
        let key = PoolKey::InterfaceMethodref(class_idx, nat_idx);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(
            key,
            PoolEntry::InterfaceMethodref(class_idx, nat_idx),
            false,
        )
    }

    pub fn add_method_handle(&mut self, ref_kind: u8, ref_index: u16) -> u16 {
        let key = PoolKey::MethodHandle(ref_kind, ref_index);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::MethodHandle(ref_kind, ref_index), false)
    }

    pub fn add_method_type(&mut self, descriptor: &str) -> u16 {
        let desc_idx = self.add_utf8(descriptor);
        let key = PoolKey::MethodType(desc_idx);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::MethodType(desc_idx), false)
    }

    pub fn add_invoke_dynamic(&mut self, bootstrap_idx: u16, name: &str, descriptor: &str) -> u16 {
        let nat_idx = self.add_name_and_type(name, descriptor);
        let key = PoolKey::InvokeDynamic(bootstrap_idx, nat_idx);
        if let Some(&idx) = self.index.get(&key) {
            return idx;
        }
        self.push_entry(key, PoolEntry::InvokeDynamic(bootstrap_idx, nat_idx), false)
    }

    pub fn write_to(&self, out: &mut Vec<u8>) {
        let count = (self.entries.len() + 1) as u16;
        out.extend_from_slice(&count.to_be_bytes());
        for entry in &self.entries {
            match entry {
                PoolEntry::Utf8(bytes) => {
                    out.push(1);
                    out.extend_from_slice(&(bytes.len() as u16).to_be_bytes());
                    out.extend_from_slice(bytes);
                }
                PoolEntry::Integer(v) => {
                    out.push(3);
                    out.extend_from_slice(&v.to_be_bytes());
                }
                PoolEntry::Float(bits) => {
                    out.push(4);
                    out.extend_from_slice(&bits.to_be_bytes());
                }
                PoolEntry::Long(v) => {
                    out.push(5);
                    out.extend_from_slice(&v.to_be_bytes());
                }
                PoolEntry::Double(bits) => {
                    out.push(6);
                    out.extend_from_slice(&bits.to_be_bytes());
                }
                PoolEntry::Class(idx) => {
                    out.push(7);
                    out.extend_from_slice(&idx.to_be_bytes());
                }
                PoolEntry::String(idx) => {
                    out.push(8);
                    out.extend_from_slice(&idx.to_be_bytes());
                }
                PoolEntry::Fieldref(c, nat) => {
                    out.push(9);
                    out.extend_from_slice(&c.to_be_bytes());
                    out.extend_from_slice(&nat.to_be_bytes());
                }
                PoolEntry::Methodref(c, nat) => {
                    out.push(10);
                    out.extend_from_slice(&c.to_be_bytes());
                    out.extend_from_slice(&nat.to_be_bytes());
                }
                PoolEntry::InterfaceMethodref(c, nat) => {
                    out.push(11);
                    out.extend_from_slice(&c.to_be_bytes());
                    out.extend_from_slice(&nat.to_be_bytes());
                }
                PoolEntry::NameAndType(n, d) => {
                    out.push(12);
                    out.extend_from_slice(&n.to_be_bytes());
                    out.extend_from_slice(&d.to_be_bytes());
                }
                PoolEntry::MethodHandle(kind, idx) => {
                    out.push(15);
                    out.push(*kind);
                    out.extend_from_slice(&idx.to_be_bytes());
                }
                PoolEntry::MethodType(idx) => {
                    out.push(16);
                    out.extend_from_slice(&idx.to_be_bytes());
                }
                PoolEntry::InvokeDynamic(bsm, nat) => {
                    out.push(18);
                    out.extend_from_slice(&bsm.to_be_bytes());
                    out.extend_from_slice(&nat.to_be_bytes());
                }
                PoolEntry::Placeholder => {}
            }
        }
    }

    fn push_entry(&mut self, key: PoolKey, entry: PoolEntry, wide: bool) -> u16 {
        let idx = (self.entries.len() + 1) as u16;
        self.entries.push(entry);
        if wide {
            self.entries.push(PoolEntry::Placeholder);
        }
        self.index.insert(key, idx);
        idx
    }

    fn encode_modified_utf8(s: &str) -> Vec<u8> {
        let mut out = Vec::with_capacity(s.len());
        for unit in s.encode_utf16() {
            if (0x0001..=0x007f).contains(&unit) {
                out.push(unit as u8);
            } else if unit <= 0x07ff {
                out.push(0xc0 | ((unit >> 6) & 0x1f) as u8);
                out.push(0x80 | (unit & 0x3f) as u8);
            } else {
                out.push(0xe0 | ((unit >> 12) & 0x0f) as u8);
                out.push(0x80 | ((unit >> 6) & 0x3f) as u8);
                out.push(0x80 | (unit & 0x3f) as u8);
            }
        }
        out
    }
}

impl Default for ConstantPool {
    fn default() -> Self {
        Self::new()
    }
}
