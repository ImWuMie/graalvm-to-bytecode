use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum RegId {
    Rax,
    Rbx,
    Rcx,
    Rdx,
    Rsi,
    Rdi,
    Rbp,
    Rsp,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
    Xmm0,
    Xmm1,
    Xmm2,
    Xmm3,
    Xmm4,
    Xmm5,
    Xmm6,
    Xmm7,
    Xmm8,
    Xmm9,
    Xmm10,
    Xmm11,
    Xmm12,
    Xmm13,
    Xmm14,
    Xmm15,
    Rip,
}

impl RegId {
    pub const COUNT: usize = 33;

    pub const ALL: [RegId; Self::COUNT] = [
        RegId::Rax,
        RegId::Rbx,
        RegId::Rcx,
        RegId::Rdx,
        RegId::Rsi,
        RegId::Rdi,
        RegId::Rbp,
        RegId::Rsp,
        RegId::R8,
        RegId::R9,
        RegId::R10,
        RegId::R11,
        RegId::R12,
        RegId::R13,
        RegId::R14,
        RegId::R15,
        RegId::Xmm0,
        RegId::Xmm1,
        RegId::Xmm2,
        RegId::Xmm3,
        RegId::Xmm4,
        RegId::Xmm5,
        RegId::Xmm6,
        RegId::Xmm7,
        RegId::Xmm8,
        RegId::Xmm9,
        RegId::Xmm10,
        RegId::Xmm11,
        RegId::Xmm12,
        RegId::Xmm13,
        RegId::Xmm14,
        RegId::Xmm15,
        RegId::Rip,
    ];

    pub fn index(self) -> usize {
        self as usize
    }

    pub fn bit(self) -> u64 {
        1u64 << (self as u8)
    }

    pub fn is_xmm(&self) -> bool {
        matches!(
            self,
            RegId::Xmm0
                | RegId::Xmm1
                | RegId::Xmm2
                | RegId::Xmm3
                | RegId::Xmm4
                | RegId::Xmm5
                | RegId::Xmm6
                | RegId::Xmm7
                | RegId::Xmm8
                | RegId::Xmm9
                | RegId::Xmm10
                | RegId::Xmm11
                | RegId::Xmm12
                | RegId::Xmm13
                | RegId::Xmm14
                | RegId::Xmm15
        )
    }

    pub fn is_gpr(&self) -> bool {
        !self.is_xmm() && *self != RegId::Rip
    }
}

pub trait TargetAbi: Send + Sync {
    fn get_abi_name(&self) -> &str;
    fn get_heap_base_register(&self) -> RegId;
    fn get_thread_register(&self) -> RegId;
    fn get_stack_pointer_register(&self) -> RegId;
    fn get_java_int_param_registers(&self) -> &[RegId];
    fn get_java_float_param_registers(&self) -> &[RegId];
    fn get_native_int_param_registers(&self) -> &[RegId];
    fn get_int_return_register(&self) -> RegId;
    fn get_float_return_register(&self) -> RegId;
}

pub struct SvmWin64Abi;

impl SvmWin64Abi {
    pub fn new() -> Self {
        Self
    }
}

impl Default for SvmWin64Abi {
    fn default() -> Self {
        Self::new()
    }
}

impl TargetAbi for SvmWin64Abi {
    fn get_abi_name(&self) -> &str {
        "SubstrateVM Windows x64"
    }

    fn get_heap_base_register(&self) -> RegId {
        RegId::R14
    }

    fn get_thread_register(&self) -> RegId {
        RegId::R15
    }

    fn get_stack_pointer_register(&self) -> RegId {
        RegId::Rsp
    }

    fn get_java_int_param_registers(&self) -> &[RegId] {
        &[
            RegId::Rdx,
            RegId::R8,
            RegId::R9,
            RegId::Rdi,
            RegId::Rsi,
            RegId::Rcx,
        ]
    }

    fn get_java_float_param_registers(&self) -> &[RegId] {
        &[RegId::Xmm0, RegId::Xmm1, RegId::Xmm2, RegId::Xmm3]
    }

    fn get_native_int_param_registers(&self) -> &[RegId] {
        &[RegId::Rcx, RegId::Rdx, RegId::R8, RegId::R9]
    }

    fn get_int_return_register(&self) -> RegId {
        RegId::Rax
    }

    fn get_float_return_register(&self) -> RegId {
        RegId::Xmm0
    }
}
