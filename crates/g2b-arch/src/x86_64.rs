use iced_x86::{
    Decoder, DecoderOptions, Formatter, Instruction, IntelFormatter, Mnemonic,
    OpKind as IcedOpKind, Register,
};

use crate::{
    ArchResult, ConditionCode, DecodedInstruction, InstructionDecoder, MemOperand, OpKind, Operand,
    RegId,
};

pub struct X86_64Decoder;

impl X86_64Decoder {
    pub fn new() -> Self {
        Self
    }

    fn map_register(reg: Register) -> Option<(RegId, u16)> {
        let width = (reg.size() * 8) as u16;
        let full = reg.full_register();
        let id = match full {
            Register::RAX => RegId::Rax,
            Register::RBX => RegId::Rbx,
            Register::RCX => RegId::Rcx,
            Register::RDX => RegId::Rdx,
            Register::RSI => RegId::Rsi,
            Register::RDI => RegId::Rdi,
            Register::RBP => RegId::Rbp,
            Register::RSP => RegId::Rsp,
            Register::R8 => RegId::R8,
            Register::R9 => RegId::R9,
            Register::R10 => RegId::R10,
            Register::R11 => RegId::R11,
            Register::R12 => RegId::R12,
            Register::R13 => RegId::R13,
            Register::R14 => RegId::R14,
            Register::R15 => RegId::R15,
            Register::RIP => RegId::Rip,
            Register::ZMM0 => RegId::Xmm0,
            Register::ZMM1 => RegId::Xmm1,
            Register::ZMM2 => RegId::Xmm2,
            Register::ZMM3 => RegId::Xmm3,
            Register::ZMM4 => RegId::Xmm4,
            Register::ZMM5 => RegId::Xmm5,
            Register::ZMM6 => RegId::Xmm6,
            Register::ZMM7 => RegId::Xmm7,
            Register::ZMM8 => RegId::Xmm8,
            Register::ZMM9 => RegId::Xmm9,
            Register::ZMM10 => RegId::Xmm10,
            Register::ZMM11 => RegId::Xmm11,
            Register::ZMM12 => RegId::Xmm12,
            Register::ZMM13 => RegId::Xmm13,
            Register::ZMM14 => RegId::Xmm14,
            Register::ZMM15 => RegId::Xmm15,
            _ => return None,
        };
        Some((id, width))
    }

    fn map_mnemonic(mnemonic: Mnemonic) -> OpKind {
        match mnemonic {
            Mnemonic::Mov => OpKind::Mov,
            Mnemonic::Movd | Mnemonic::Movq | Mnemonic::Vmovd | Mnemonic::Vmovq => OpKind::MovBits,
            Mnemonic::Movss | Mnemonic::Vmovss => OpKind::MovSs,
            Mnemonic::Movsd
            | Mnemonic::Vmovsd
            | Mnemonic::Movapd
            | Mnemonic::Vmovapd
            | Mnemonic::Movaps
            | Mnemonic::Vmovaps
            | Mnemonic::Movupd
            | Mnemonic::Vmovupd
            | Mnemonic::Movups
            | Mnemonic::Vmovups => OpKind::MovSd,
            Mnemonic::Movdqu
            | Mnemonic::Vmovdqu
            | Mnemonic::Movdqa
            | Mnemonic::Vmovdqa
            | Mnemonic::Vmovdqu32
            | Mnemonic::Vmovdqu64 => OpKind::VecMov,
            Mnemonic::Por
            | Mnemonic::Vpor
            | Mnemonic::Orps
            | Mnemonic::Vorps
            | Mnemonic::Orpd
            | Mnemonic::Vorpd => OpKind::VecOr,
            Mnemonic::Ptest | Mnemonic::Vptest => OpKind::VecTest,
            Mnemonic::Pcmpeqb
            | Mnemonic::Vpcmpeqb
            | Mnemonic::Pcmpeqw
            | Mnemonic::Vpcmpeqw
            | Mnemonic::Pcmpeqd
            | Mnemonic::Vpcmpeqd
            | Mnemonic::Pcmpeqq
            | Mnemonic::Vpcmpeqq => OpKind::VecCmpEq,
            Mnemonic::Movzx => OpKind::MovZx,
            Mnemonic::Movsx | Mnemonic::Movsxd => OpKind::MovSx,
            Mnemonic::Lea => OpKind::Lea,
            Mnemonic::Add => OpKind::Add,
            Mnemonic::Sub => OpKind::Sub,
            Mnemonic::Inc => OpKind::Inc,
            Mnemonic::Dec => OpKind::Dec,
            Mnemonic::Imul => OpKind::IMul,
            Mnemonic::Mul => OpKind::Mul,
            Mnemonic::Idiv => OpKind::IDiv,
            Mnemonic::Div => OpKind::Div,
            Mnemonic::Addss | Mnemonic::Vaddss => OpKind::AddSs,
            Mnemonic::Addsd | Mnemonic::Vaddsd => OpKind::AddSd,
            Mnemonic::Subss | Mnemonic::Vsubss => OpKind::SubSs,
            Mnemonic::Subsd | Mnemonic::Vsubsd => OpKind::SubSd,
            Mnemonic::Mulss | Mnemonic::Vmulss => OpKind::MulSs,
            Mnemonic::Mulsd | Mnemonic::Vmulsd => OpKind::MulSd,
            Mnemonic::Divss | Mnemonic::Vdivss => OpKind::DivSs,
            Mnemonic::Divsd | Mnemonic::Vdivsd => OpKind::DivSd,
            Mnemonic::Sqrtss | Mnemonic::Vsqrtss => OpKind::SqrtSs,
            Mnemonic::Sqrtsd | Mnemonic::Vsqrtsd => OpKind::SqrtSd,
            Mnemonic::Cvtsi2ss | Mnemonic::Vcvtsi2ss => OpKind::CvtSi2Ss,
            Mnemonic::Cvtsi2sd | Mnemonic::Vcvtsi2sd => OpKind::CvtSi2Sd,
            Mnemonic::Cvttss2si | Mnemonic::Vcvttss2si => OpKind::CvtTss2Si,
            Mnemonic::Cvttsd2si | Mnemonic::Vcvttsd2si => OpKind::CvtTsd2Si,
            Mnemonic::Cvtss2si | Mnemonic::Vcvtss2si => OpKind::CvtSs2Si,
            Mnemonic::Cvtsd2si | Mnemonic::Vcvtsd2si => OpKind::CvtSd2Si,
            Mnemonic::Cvtss2sd | Mnemonic::Vcvtss2sd => OpKind::CvtSs2Sd,
            Mnemonic::Cvtsd2ss | Mnemonic::Vcvtsd2ss => OpKind::CvtSd2Ss,
            Mnemonic::Ucomiss | Mnemonic::Vucomiss | Mnemonic::Comiss | Mnemonic::Vcomiss => {
                OpKind::UComiSs
            }
            Mnemonic::Ucomisd | Mnemonic::Vucomisd | Mnemonic::Comisd | Mnemonic::Vcomisd => {
                OpKind::UComiSd
            }
            Mnemonic::Roundsd | Mnemonic::Vroundsd => OpKind::RoundSd,
            Mnemonic::Roundss | Mnemonic::Vroundss => OpKind::RoundSs,
            Mnemonic::Neg => OpKind::Neg,
            Mnemonic::Not => OpKind::Not,
            Mnemonic::And | Mnemonic::Andn => OpKind::And,
            Mnemonic::Andps
            | Mnemonic::Vandps
            | Mnemonic::Andpd
            | Mnemonic::Vandpd
            | Mnemonic::Pand
            | Mnemonic::Vpand => OpKind::AndFp,
            Mnemonic::Or => OpKind::Or,
            Mnemonic::Xor => OpKind::Xor,
            Mnemonic::Pxor
            | Mnemonic::Vpxor
            | Mnemonic::Xorps
            | Mnemonic::Vxorps
            | Mnemonic::Xorpd
            | Mnemonic::Vxorpd => OpKind::XorFp,
            Mnemonic::Shl | Mnemonic::Sal | Mnemonic::Shlx => OpKind::Shl,
            Mnemonic::Shr | Mnemonic::Shrx => OpKind::Shr,
            Mnemonic::Sar | Mnemonic::Sarx => OpKind::Sar,
            Mnemonic::Rol => OpKind::Rol,
            Mnemonic::Ror | Mnemonic::Rorx => OpKind::Ror,
            Mnemonic::Cmp => OpKind::Cmp,
            Mnemonic::Test => OpKind::Test,
            Mnemonic::Jmp => OpKind::Jmp,
            Mnemonic::Je => OpKind::Jcc(ConditionCode::Eq),
            Mnemonic::Jne => OpKind::Jcc(ConditionCode::Ne),
            Mnemonic::Jl => OpKind::Jcc(ConditionCode::Lt),
            Mnemonic::Jle => OpKind::Jcc(ConditionCode::Le),
            Mnemonic::Jg => OpKind::Jcc(ConditionCode::Gt),
            Mnemonic::Jge => OpKind::Jcc(ConditionCode::Ge),
            Mnemonic::Jb => OpKind::Jcc(ConditionCode::Below),
            Mnemonic::Jbe => OpKind::Jcc(ConditionCode::BelowEq),
            Mnemonic::Ja => OpKind::Jcc(ConditionCode::Above),
            Mnemonic::Jae => OpKind::Jcc(ConditionCode::AboveEq),
            Mnemonic::Js => OpKind::Jcc(ConditionCode::Sign),
            Mnemonic::Jns => OpKind::Jcc(ConditionCode::NoSign),
            Mnemonic::Jo => OpKind::Jcc(ConditionCode::Overflow),
            Mnemonic::Jno => OpKind::Jcc(ConditionCode::NoOverflow),
            Mnemonic::Jp => OpKind::Jcc(ConditionCode::Parity),
            Mnemonic::Jnp => OpKind::Jcc(ConditionCode::NoParity),
            Mnemonic::Sete => OpKind::SetCc(ConditionCode::Eq),
            Mnemonic::Setne => OpKind::SetCc(ConditionCode::Ne),
            Mnemonic::Setl => OpKind::SetCc(ConditionCode::Lt),
            Mnemonic::Setle => OpKind::SetCc(ConditionCode::Le),
            Mnemonic::Setg => OpKind::SetCc(ConditionCode::Gt),
            Mnemonic::Setge => OpKind::SetCc(ConditionCode::Ge),
            Mnemonic::Setb => OpKind::SetCc(ConditionCode::Below),
            Mnemonic::Setbe => OpKind::SetCc(ConditionCode::BelowEq),
            Mnemonic::Seta => OpKind::SetCc(ConditionCode::Above),
            Mnemonic::Setae => OpKind::SetCc(ConditionCode::AboveEq),
            Mnemonic::Sets => OpKind::SetCc(ConditionCode::Sign),
            Mnemonic::Setns => OpKind::SetCc(ConditionCode::NoSign),
            Mnemonic::Cmove => OpKind::CMov(ConditionCode::Eq),
            Mnemonic::Cmovne => OpKind::CMov(ConditionCode::Ne),
            Mnemonic::Cmovl => OpKind::CMov(ConditionCode::Lt),
            Mnemonic::Cmovle => OpKind::CMov(ConditionCode::Le),
            Mnemonic::Cmovg => OpKind::CMov(ConditionCode::Gt),
            Mnemonic::Cmovge => OpKind::CMov(ConditionCode::Ge),
            Mnemonic::Cmovb => OpKind::CMov(ConditionCode::Below),
            Mnemonic::Cmovbe => OpKind::CMov(ConditionCode::BelowEq),
            Mnemonic::Cmova => OpKind::CMov(ConditionCode::Above),
            Mnemonic::Cmovae => OpKind::CMov(ConditionCode::AboveEq),
            Mnemonic::Cmovs => OpKind::CMov(ConditionCode::Sign),
            Mnemonic::Cmovns => OpKind::CMov(ConditionCode::NoSign),
            Mnemonic::Cmovp => OpKind::CMov(ConditionCode::Parity),
            Mnemonic::Cmovnp => OpKind::CMov(ConditionCode::NoParity),
            Mnemonic::Call => OpKind::Call,
            Mnemonic::Ret => OpKind::Ret,
            Mnemonic::Push => OpKind::Push,
            Mnemonic::Pop => OpKind::Pop,
            Mnemonic::Cdq => OpKind::Cdq,
            Mnemonic::Cqo => OpKind::Cqo,
            Mnemonic::Popcnt => OpKind::PopCnt,
            Mnemonic::Lzcnt => OpKind::LzCnt,
            Mnemonic::Tzcnt => OpKind::TzCnt,
            Mnemonic::Bswap => OpKind::Bswap,
            Mnemonic::Bt => OpKind::Bt,
            Mnemonic::Cmpxchg => OpKind::CmpXchg,
            Mnemonic::Xadd => OpKind::XAdd,
            Mnemonic::Xchg => OpKind::Xchg,
            Mnemonic::Movsb | Mnemonic::Movsw | Mnemonic::Movsq => OpKind::RepMovsb,
            Mnemonic::Stosb | Mnemonic::Stosw | Mnemonic::Stosd | Mnemonic::Stosq => {
                OpKind::RepStosb
            }
            Mnemonic::Nop | Mnemonic::Fnop | Mnemonic::Endbr64 | Mnemonic::Vzeroupper => {
                OpKind::Nop
            }
            Mnemonic::Ud2 | Mnemonic::Int3 | Mnemonic::Hlt => OpKind::Trap,
            _ => OpKind::Unknown,
        }
    }

    fn extract_operands(instr: &Instruction) -> Vec<Operand> {
        let mut ops = Vec::with_capacity(instr.op_count() as usize);
        for i in 0..instr.op_count() {
            let kind = instr.op_kind(i);
            let mapped = match kind {
                IcedOpKind::Register => {
                    if let Some((reg, width_bits)) = Self::map_register(instr.op_register(i)) {
                        Operand::Reg { reg, width_bits }
                    } else {
                        continue;
                    }
                }
                IcedOpKind::Immediate8 => Operand::Imm(instr.immediate8() as i8 as i64),
                IcedOpKind::Immediate8_2nd => Operand::Imm(instr.immediate8_2nd() as i8 as i64),
                IcedOpKind::Immediate16 => Operand::Imm(instr.immediate16() as i16 as i64),
                IcedOpKind::Immediate32 => Operand::Imm(instr.immediate32() as i32 as i64),
                IcedOpKind::Immediate64 => Operand::Imm(instr.immediate64() as i64),
                IcedOpKind::Immediate8to16 => Operand::Imm(instr.immediate8to16() as i64),
                IcedOpKind::Immediate8to32 => Operand::Imm(instr.immediate8to32() as i64),
                IcedOpKind::Immediate8to64 => Operand::Imm(instr.immediate8to64()),
                IcedOpKind::Immediate32to64 => Operand::Imm(instr.immediate32to64()),
                IcedOpKind::NearBranch16 | IcedOpKind::NearBranch32 | IcedOpKind::NearBranch64 => {
                    Operand::BranchTarget(instr.near_branch_target())
                }
                IcedOpKind::Memory => {
                    let base = if instr.memory_base() == Register::None {
                        None
                    } else {
                        Self::map_register(instr.memory_base()).map(|(r, _)| r)
                    };
                    let index = if instr.memory_index() == Register::None {
                        None
                    } else {
                        Self::map_register(instr.memory_index()).map(|(r, _)| r)
                    };
                    let scale = instr.memory_index_scale() as u8;
                    let disp = if base == Some(RegId::Rip) {
                        instr.ip_rel_memory_address() as i64
                    } else {
                        instr.memory_displacement64() as i64
                    };
                    let size_bytes = instr.memory_size().size() as u8;
                    Operand::Mem(MemOperand::new(base, index, scale, disp, size_bytes))
                }
                _ => continue,
            };
            ops.push(mapped);
        }
        ops
    }
}

impl Default for X86_64Decoder {
    fn default() -> Self {
        Self::new()
    }
}

impl InstructionDecoder for X86_64Decoder {
    fn decode_block(&self, bytes: &[u8], start_va: u64) -> ArchResult<Vec<DecodedInstruction>> {
        self.decode_block_impl(bytes, start_va, true)
    }

    fn decode_block_fast(
        &self,
        bytes: &[u8],
        start_va: u64,
    ) -> ArchResult<Vec<DecodedInstruction>> {
        self.decode_block_impl(bytes, start_va, false)
    }
}

impl X86_64Decoder {
    fn decode_block_impl(
        &self,
        bytes: &[u8],
        start_va: u64,
        format_all_text: bool,
    ) -> ArchResult<Vec<DecodedInstruction>> {
        let mut decoder = Decoder::with_ip(64, bytes, start_va, DecoderOptions::NONE);
        let mut formatter = IntelFormatter::new();
        let mut result = Vec::with_capacity(bytes.len() / 4 + 4);
        let mut instr = Instruction::default();

        while decoder.can_decode() {
            decoder.decode_out(&mut instr);
            let op = if instr.mnemonic() == Mnemonic::Xchg
                && instr.op_count() == 2
                && instr.op0_kind() == IcedOpKind::Register
                && instr.op1_kind() == IcedOpKind::Register
                && instr.op0_register() == instr.op1_register()
                && instr.op0_register().size() != 4
            {
                OpKind::Nop
            } else {
                Self::map_mnemonic(instr.mnemonic())
            };
            let mut text = String::new();
            if format_all_text || op == OpKind::Unknown {
                formatter.format(&instr, &mut text);
            }
            let operands = Self::extract_operands(&instr);
            result.push(DecodedInstruction::new(
                instr.ip(),
                instr.len() as u8,
                op,
                operands,
                text,
                instr.has_lock_prefix(),
            ));
        }

        Ok(result)
    }
}
