use serde::{Deserialize, Serialize};

use crate::{ArchResult, RegId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ConditionCode {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Below,
    BelowEq,
    Above,
    AboveEq,
    Sign,
    NoSign,
    Overflow,
    NoOverflow,
    Parity,
    NoParity,
}

impl ConditionCode {
    pub fn invert(&self) -> Self {
        match self {
            ConditionCode::Eq => ConditionCode::Ne,
            ConditionCode::Ne => ConditionCode::Eq,
            ConditionCode::Lt => ConditionCode::Ge,
            ConditionCode::Le => ConditionCode::Gt,
            ConditionCode::Gt => ConditionCode::Le,
            ConditionCode::Ge => ConditionCode::Lt,
            ConditionCode::Below => ConditionCode::AboveEq,
            ConditionCode::BelowEq => ConditionCode::Above,
            ConditionCode::Above => ConditionCode::BelowEq,
            ConditionCode::AboveEq => ConditionCode::Below,
            ConditionCode::Sign => ConditionCode::NoSign,
            ConditionCode::NoSign => ConditionCode::Sign,
            ConditionCode::Overflow => ConditionCode::NoOverflow,
            ConditionCode::NoOverflow => ConditionCode::Overflow,
            ConditionCode::Parity => ConditionCode::NoParity,
            ConditionCode::NoParity => ConditionCode::Parity,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemOperand {
    base: Option<RegId>,
    index: Option<RegId>,
    scale: u8,
    displacement: i64,
    size_bytes: u8,
}

impl MemOperand {
    pub fn new(
        base: Option<RegId>,
        index: Option<RegId>,
        scale: u8,
        displacement: i64,
        size_bytes: u8,
    ) -> Self {
        Self {
            base,
            index,
            scale,
            displacement,
            size_bytes,
        }
    }

    pub fn get_base(&self) -> Option<RegId> {
        self.base
    }

    pub fn get_index(&self) -> Option<RegId> {
        self.index
    }

    pub fn get_scale(&self) -> u8 {
        self.scale
    }

    pub fn get_displacement(&self) -> i64 {
        self.displacement
    }

    pub fn get_size_bytes(&self) -> u8 {
        self.size_bytes
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Operand {
    Reg { reg: RegId, width_bits: u16 },
    Imm(i64),
    Mem(MemOperand),
    BranchTarget(u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum OpKind {
    Mov,
    MovZx,
    MovSx,
    MovSs,
    MovSd,
    MovBits,
    Lea,
    Add,
    Sub,
    Inc,
    Dec,
    IMul,
    Mul,
    IDiv,
    Div,
    AddSs,
    AddSd,
    SubSs,
    SubSd,
    MulSs,
    MulSd,
    DivSs,
    DivSd,
    SqrtSs,
    SqrtSd,
    CvtSi2Ss,
    CvtSi2Sd,
    CvtTss2Si,
    CvtTsd2Si,
    CvtSs2Si,
    CvtSd2Si,
    CvtSs2Sd,
    CvtSd2Ss,
    UComiSs,
    UComiSd,
    RoundSd,
    RoundSs,
    Neg,
    Not,
    And,
    Or,
    Xor,
    XorFp,
    AndFp,
    VecMov,
    VecOr,
    VecTest,
    VecCmpEq,
    Shl,
    Shr,
    Sar,
    Rol,
    Ror,
    Cmp,
    Test,
    SetCc(ConditionCode),
    CMov(ConditionCode),
    Jmp,
    Jcc(ConditionCode),
    Call,
    Ret,
    Push,
    Pop,
    Cdq,
    Cqo,
    PopCnt,
    LzCnt,
    TzCnt,
    Bswap,
    Bt,
    CmpXchg,
    XAdd,
    Xchg,
    RepMovsb,
    RepStosb,
    Nop,
    Trap,
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DecodedInstruction {
    address: u64,
    length: u8,
    op: OpKind,
    operands: Vec<Operand>,
    text: String,
    has_lock_prefix: bool,
}

impl DecodedInstruction {
    pub fn new(
        address: u64,
        length: u8,
        op: OpKind,
        operands: Vec<Operand>,
        text: String,
        has_lock_prefix: bool,
    ) -> Self {
        Self {
            address,
            length,
            op,
            operands,
            text,
            has_lock_prefix,
        }
    }

    pub fn get_next_address(&self) -> u64 {
        self.address + self.length as u64
    }

    pub fn get_address(&self) -> u64 {
        self.address
    }

    pub fn get_length(&self) -> u8 {
        self.length
    }

    pub fn get_op(&self) -> OpKind {
        self.op
    }

    pub fn get_operands(&self) -> &[Operand] {
        &self.operands
    }

    pub fn get_text(&self) -> &str {
        &self.text
    }

    pub fn has_lock_prefix(&self) -> bool {
        self.has_lock_prefix
    }
}

pub trait InstructionDecoder: Send + Sync {
    fn decode_block(&self, bytes: &[u8], start_va: u64) -> ArchResult<Vec<DecodedInstruction>>;

    fn decode_block_fast(
        &self,
        bytes: &[u8],
        start_va: u64,
    ) -> ArchResult<Vec<DecodedInstruction>> {
        self.decode_block(bytes, start_va)
    }
}
