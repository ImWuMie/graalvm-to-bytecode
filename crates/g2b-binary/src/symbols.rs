use std::collections::HashMap;
use std::fs;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::{BinaryError, BinaryResult};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymbolEntry {
    address: u64,
    name: String,
    size: Option<u64>,
}

impl SymbolEntry {
    pub fn new(address: u64, name: String, size: Option<u64>) -> Self {
        Self {
            address,
            name,
            size,
        }
    }

    pub fn get_address(&self) -> u64 {
        self.address
    }

    pub fn get_name(&self) -> &str {
        &self.name
    }

    pub fn get_size(&self) -> Option<u64> {
        self.size
    }
}

pub trait SymbolProvider: Send + Sync {
    fn resolve_address(&self, va: u64) -> Option<&str>;
    fn find_by_name(&self, name: &str) -> Option<u64>;
    fn get_all_symbols(&self) -> &[SymbolEntry];
}

pub struct NullSymbolProvider;

impl SymbolProvider for NullSymbolProvider {
    fn resolve_address(&self, _va: u64) -> Option<&str> {
        None
    }

    fn find_by_name(&self, _name: &str) -> Option<u64> {
        None
    }

    fn get_all_symbols(&self) -> &[SymbolEntry] {
        &[]
    }
}

pub struct MapSymbolProvider {
    entries: Vec<SymbolEntry>,
    by_address: HashMap<u64, usize>,
    by_name: HashMap<String, usize>,
}

impl MapSymbolProvider {
    pub fn new(entries: Vec<SymbolEntry>) -> Self {
        let mut by_address = HashMap::with_capacity(entries.len());
        let mut by_name = HashMap::with_capacity(entries.len());
        for (idx, entry) in entries.iter().enumerate() {
            by_address.insert(entry.get_address(), idx);
            by_name.insert(entry.get_name().to_string(), idx);
        }
        Self {
            entries,
            by_address,
            by_name,
        }
    }

    pub fn from_json_file(path: impl AsRef<Path>) -> BinaryResult<Self> {
        let text = fs::read_to_string(path)?;
        if let Ok(entries) = serde_json::from_str::<Vec<SymbolEntry>>(&text) {
            return Ok(Self::new(entries));
        }
        let map: HashMap<String, String> = serde_json::from_str(&text)
            .map_err(|e| BinaryError::Parse(format!("invalid symbol json: {e}")))?;
        let mut entries = Vec::with_capacity(map.len());
        for (addr_str, name) in map {
            let trimmed = addr_str
                .trim()
                .strip_prefix("0x")
                .or_else(|| addr_str.trim().strip_prefix("0X"))
                .unwrap_or(addr_str.trim());
            let addr = u64::from_str_radix(trimmed, 16).map_err(|e| {
                BinaryError::Parse(format!("invalid hex address '{addr_str}': {e}"))
            })?;
            entries.push(SymbolEntry::new(addr, name, None));
        }
        Ok(Self::new(entries))
    }
}

impl SymbolProvider for MapSymbolProvider {
    fn resolve_address(&self, va: u64) -> Option<&str> {
        self.by_address
            .get(&va)
            .map(|&idx| self.entries[idx].get_name())
    }

    fn find_by_name(&self, name: &str) -> Option<u64> {
        self.by_name
            .get(name)
            .map(|&idx| self.entries[idx].get_address())
    }

    fn get_all_symbols(&self) -> &[SymbolEntry] {
        &self.entries
    }
}
