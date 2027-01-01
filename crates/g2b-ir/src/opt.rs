mod allocation;
mod wrapper;
pub(crate) use allocation::NativeAllocations;

use std::collections::{HashMap, HashSet};

use serde::{Deserialize, Serialize};

use crate::jdk_catalog::{JdkApiCatalog, JdkSymbols};
use crate::jir::LocalId;
use crate::parallel::ParallelRunner;
use crate::{
    BinaryOp, InvokeKind, JavaType, JirClass, JirCmp, JirExpr, JirLocal, JirMethod, JirStmt,
    JirTerminator, UnaryOp,
};

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct OptimizeStats {
    algebraic_folds: usize,
    magic_divs_recovered: usize,
    selects_reduced: usize,
    casts_elided: usize,
    locals_refined: usize,
    ctors_paired: usize,
    idioms_folded: usize,
}

impl OptimizeStats {
    pub fn merge(&mut self, other: &OptimizeStats) {
        self.algebraic_folds += other.algebraic_folds;
        self.magic_divs_recovered += other.magic_divs_recovered;
        self.selects_reduced += other.selects_reduced;
        self.casts_elided += other.casts_elided;
        self.locals_refined += other.locals_refined;
        self.ctors_paired += other.ctors_paired;
        self.idioms_folded += other.idioms_folded;
    }

    pub fn get_algebraic_folds(&self) -> usize {
        self.algebraic_folds
    }

    pub fn get_magic_divs_recovered(&self) -> usize {
        self.magic_divs_recovered
    }

    pub fn get_selects_reduced(&self) -> usize {
        self.selects_reduced
    }

    pub fn get_casts_elided(&self) -> usize {
        self.casts_elided
    }

    pub fn get_locals_refined(&self) -> usize {
        self.locals_refined
    }

    pub fn get_ctors_paired(&self) -> usize {
        self.ctors_paired
    }

    pub fn get_idioms_folded(&self) -> usize {
        self.idioms_folded
    }
}

pub struct JirOptimizePass;

impl JirOptimizePass {
    pub fn run(classes: &mut [JirClass]) -> OptimizeStats {
        Self::run_with_jdk(classes, JdkApiCatalog::system())
    }

    pub fn run_with_jdk(classes: &mut [JirClass], jdk: &JdkSymbols) -> OptimizeStats {
        let mut known_app_ctors: HashSet<(String, String)> = HashSet::new();
        for cls in classes.iter() {
            if (cls.get_access_flags() & 0x0200) != 0 {
                continue;
            }
            for m in cls.get_methods() {
                if m.get_name() == "<init>" {
                    let desc = m.get_signature().get_descriptor();
                    if desc != "()V" {
                        known_app_ctors.insert((cls.get_internal_name().to_string(), desc));
                    }
                }
            }
        }

        let methods: Vec<&mut JirMethod> = classes
            .iter_mut()
            .flat_map(|cls| cls.get_methods_mut().iter_mut())
            .collect();
        let per_method = ParallelRunner::par_for_each_mut_lpt(
            methods,
            |m| m.get_blocks().len(),
            |method| Self::optimize_method_internal(method, Some(&known_app_ctors), None, jdk),
        );
        let mut total = OptimizeStats::default();
        for s in &per_method {
            total.merge(s);
        }
        total
    }

    pub fn optimize_method(
        method: &mut JirMethod,
        known_classes: &HashSet<String>,
    ) -> OptimizeStats {
        Self::optimize_method_internal(method, None, Some(known_classes), JdkApiCatalog::system())
    }

    fn optimize_method_internal(
        method: &mut JirMethod,
        known_app_ctors: Option<&HashSet<(String, String)>>,
        known_classes: Option<&HashSet<String>>,
        jdk: &JdkSymbols,
    ) -> OptimizeStats {
        let mut stats = OptimizeStats::default();
        if method.get_blocks().is_empty() {
            return stats;
        }

        Self::fold_algebraic_and_magic_div(method, &mut stats);
        Self::optimize_selects_and_booleans(method, &mut stats);
        Self::recognize_aot_idioms(method, &mut stats);
        Self::pair_new_object_and_init(method, known_app_ctors, known_classes, jdk, &mut stats);
        Self::refine_types_and_elide_casts(method, &mut stats);

        stats
    }

    fn fold_algebraic_and_magic_div(method: &mut JirMethod, stats: &mut OptimizeStats) {
        for blk in method.get_blocks_mut() {
            let mut sym: HashMap<LocalId, JirExpr> = HashMap::new();
            let mut sym_deps: HashMap<LocalId, Vec<LocalId>> = HashMap::new();
            let mut consts: HashMap<LocalId, JirExpr> = HashMap::new();

            for stmt in blk.get_stmts_mut() {
                match stmt {
                    JirStmt::Assign { dst, expr } => {
                        let d = *dst;
                        *expr = Self::simplify_expr(expr.clone(), &consts, &sym, stats);
                        if let Some(div_or_rem) = Self::match_magic_div_or_rem(expr, &sym) {
                            *expr = div_or_rem;
                            stats.magic_divs_recovered += 1;
                        }
                        let new_expr_for_sym = if Self::expr_uses_local(expr, d) {
                            Self::subst_local_in_expr(expr, d, sym.get(&d))
                        } else {
                            Some(expr.clone())
                        };
                        Self::invalidate_sym(&mut sym, &mut sym_deps, d);
                        consts.remove(&d);
                        if Self::is_simple_const(expr) {
                            consts.insert(d, expr.clone());
                        }
                        if let Some(se) = new_expr_for_sym
                            && Self::is_pure_symbolic(&se)
                            && Self::expr_depth(&se) <= 6
                        {
                            Self::record_sym_deps(&se, d, &mut sym_deps);
                            sym.insert(d, se);
                        }
                    }
                    JirStmt::StoreStatic { value, .. } => {
                        *value = Self::simplify_expr(value.clone(), &consts, &sym, stats);
                    }
                    JirStmt::StoreField { object, value, .. } => {
                        *object = Self::simplify_expr(object.clone(), &consts, &sym, stats);
                        *value = Self::simplify_expr(value.clone(), &consts, &sym, stats);
                    }
                    JirStmt::StoreArray {
                        array,
                        index,
                        value,
                        ..
                    } => {
                        *array = Self::simplify_expr(array.clone(), &consts, &sym, stats);
                        *index = Self::simplify_expr(index.clone(), &consts, &sym, stats);
                        *value = Self::simplify_expr(value.clone(), &consts, &sym, stats);
                    }
                    JirStmt::Invoke { dst, args, .. } | JirStmt::NewInstance { dst, args, .. } => {
                        for arg in args.iter_mut() {
                            *arg = Self::simplify_expr(arg.clone(), &consts, &sym, stats);
                        }
                        if let Some(d) = *dst {
                            Self::invalidate_sym(&mut sym, &mut sym_deps, d);
                            consts.remove(&d);
                        }
                    }
                    JirStmt::StringConcat { dst, args, .. } => {
                        for arg in args.iter_mut() {
                            *arg = Self::simplify_expr(arg.clone(), &consts, &sym, stats);
                        }
                        Self::invalidate_sym(&mut sym, &mut sym_deps, *dst);
                        consts.remove(dst);
                    }
                    JirStmt::DiagnosticStub { .. } => {}
                }
            }

            let mut term = blk.get_terminator().clone();
            match &mut term {
                JirTerminator::CondBranch { lhs, rhs, .. } => {
                    *lhs = Self::simplify_expr(lhs.clone(), &consts, &sym, stats);
                    *rhs = Self::simplify_expr(rhs.clone(), &consts, &sym, stats);
                }
                JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                    *e = Self::simplify_expr(e.clone(), &consts, &sym, stats);
                }
                JirTerminator::TableSwitch { index, .. } => {
                    *index = Self::simplify_expr(index.clone(), &consts, &sym, stats);
                }
                JirTerminator::LookupSwitch { key, .. } => {
                    *key = Self::simplify_expr(key.clone(), &consts, &sym, stats);
                }
                _ => {}
            }
            blk.set_terminator(term);
        }
    }

    fn simplify_expr(
        expr: JirExpr,
        consts: &HashMap<LocalId, JirExpr>,
        sym: &HashMap<LocalId, JirExpr>,
        stats: &mut OptimizeStats,
    ) -> JirExpr {
        match expr {
            JirExpr::Local(id, ty) => {
                if let Some(c) = consts.get(&id)
                    && Self::const_matches_type(c, &ty)
                {
                    stats.algebraic_folds += 1;
                    return c.clone();
                }
                JirExpr::Local(id, ty)
            }
            JirExpr::Unary {
                op,
                operand,
                java_type,
            } => {
                let inner = Self::simplify_expr(*operand, consts, sym, stats);
                if let Some(folded) = Self::fold_const_unary(op, &inner, &java_type) {
                    stats.algebraic_folds += 1;
                    return folded;
                }
                match (op, &inner) {
                    (
                        UnaryOp::Neg,
                        JirExpr::Unary {
                            op: UnaryOp::Neg,
                            operand: x,
                            ..
                        },
                    ) => {
                        stats.algebraic_folds += 1;
                        return (**x).clone();
                    }
                    (
                        UnaryOp::BitNot,
                        JirExpr::Unary {
                            op: UnaryOp::BitNot,
                            operand: x,
                            ..
                        },
                    ) => {
                        stats.algebraic_folds += 1;
                        return (**x).clone();
                    }
                    (
                        UnaryOp::L2I,
                        JirExpr::Unary {
                            op: UnaryOp::I2L | UnaryOp::U32ToL,
                            operand: x,
                            ..
                        },
                    ) => {
                        stats.algebraic_folds += 1;
                        return (**x).clone();
                    }
                    (
                        UnaryOp::I2B,
                        JirExpr::Unary {
                            op: UnaryOp::I2B, ..
                        },
                    )
                    | (
                        UnaryOp::I2S,
                        JirExpr::Unary {
                            op: UnaryOp::I2S, ..
                        },
                    )
                    | (
                        UnaryOp::I2C,
                        JirExpr::Unary {
                            op: UnaryOp::I2C, ..
                        },
                    ) => {
                        stats.algebraic_folds += 1;
                        return inner;
                    }
                    _ => {}
                }
                if let (UnaryOp::L2I, JirExpr::Local(lid, JavaType::Long)) = (op, &inner)
                    && let Some(JirExpr::Unary {
                        op: UnaryOp::I2L | UnaryOp::U32ToL,
                        operand: orig,
                        ..
                    }) = sym.get(lid)
                {
                    stats.algebraic_folds += 1;
                    return (**orig).clone();
                }
                JirExpr::Unary {
                    op,
                    operand: Box::new(inner),
                    java_type,
                }
            }
            JirExpr::Binary {
                op,
                lhs,
                rhs,
                java_type,
            } => {
                let l = Self::simplify_expr(*lhs, consts, sym, stats);
                let r = Self::simplify_expr(*rhs, consts, sym, stats);
                if let Some(folded) = Self::fold_const_binary(op, &l, &r, &java_type) {
                    stats.algebraic_folds += 1;
                    return folded;
                }
                if let Some(alg) = Self::simplify_binary_algebraic(op, &l, &r, &java_type, sym) {
                    stats.algebraic_folds += 1;
                    return alg;
                }
                JirExpr::Binary {
                    op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    java_type,
                }
            }
            JirExpr::Select {
                lhs,
                rhs,
                cmp,
                true_val,
                false_val,
                java_type,
            } => {
                let l = Self::simplify_expr(*lhs, consts, sym, stats);
                let r = Self::simplify_expr(*rhs, consts, sym, stats);
                let tv = Self::simplify_expr(*true_val, consts, sym, stats);
                let fv = Self::simplify_expr(*false_val, consts, sym, stats);
                if Self::expr_eq(&tv, &fv) {
                    stats.selects_reduced += 1;
                    return tv;
                }
                if let (JirExpr::ConstInt(a), JirExpr::ConstInt(b)) = (&l, &r) {
                    stats.selects_reduced += 1;
                    return if Self::eval_cmp_i32(*a, *b, cmp) {
                        tv
                    } else {
                        fv
                    };
                }
                JirExpr::Select {
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    cmp,
                    true_val: Box::new(tv),
                    false_val: Box::new(fv),
                    java_type,
                }
            }
            JirExpr::LoadField {
                object,
                owner,
                name,
                desc,
                java_type,
            } => JirExpr::LoadField {
                object: Box::new(Self::simplify_expr(*object, consts, sym, stats)),
                owner,
                name,
                desc,
                java_type,
            },
            JirExpr::ArrayLength(a) => {
                JirExpr::ArrayLength(Box::new(Self::simplify_expr(*a, consts, sym, stats)))
            }
            JirExpr::LoadArray {
                array,
                index,
                elem_type,
            } => JirExpr::LoadArray {
                array: Box::new(Self::simplify_expr(*array, consts, sym, stats)),
                index: Box::new(Self::simplify_expr(*index, consts, sym, stats)),
                elem_type,
            },
            JirExpr::LoadUtf16CharLE {
                byte_array,
                byte_index,
            } => JirExpr::LoadUtf16CharLE {
                byte_array: Box::new(Self::simplify_expr(*byte_array, consts, sym, stats)),
                byte_index: Box::new(Self::simplify_expr(*byte_index, consts, sym, stats)),
            },
            JirExpr::StringUtf16Bytes(s) => {
                JirExpr::StringUtf16Bytes(Box::new(Self::simplify_expr(*s, consts, sym, stats)))
            }
            JirExpr::NewArray { elem_type, length } => JirExpr::NewArray {
                elem_type,
                length: Box::new(Self::simplify_expr(*length, consts, sym, stats)),
            },
            JirExpr::InstanceOf { expr, class_name } => JirExpr::InstanceOf {
                expr: Box::new(Self::simplify_expr(*expr, consts, sym, stats)),
                class_name,
            },
            JirExpr::CheckCast {
                expr,
                class_name,
                java_type,
            } => JirExpr::CheckCast {
                expr: Box::new(Self::simplify_expr(*expr, consts, sym, stats)),
                class_name,
                java_type,
            },
            JirExpr::InvokeDynamicLambda {
                info,
                captured_args,
            } => JirExpr::InvokeDynamicLambda {
                info,
                captured_args: captured_args
                    .into_iter()
                    .map(|a| Self::simplify_expr(a, consts, sym, stats))
                    .collect(),
            },
            other => other,
        }
    }

    fn simplify_binary_algebraic(
        op: BinaryOp,
        l: &JirExpr,
        r: &JirExpr,
        ty: &JavaType,
        sym: &HashMap<LocalId, JirExpr>,
    ) -> Option<JirExpr> {
        let is_long = *ty == JavaType::Long;
        let is_int = ty.is_int_like();
        if !is_int && !is_long {
            return None;
        }
        let zero = || {
            if is_long {
                JirExpr::ConstLong(0)
            } else {
                JirExpr::ConstInt(0)
            }
        };
        let is_zero = |e: &JirExpr| matches!(e, JirExpr::ConstInt(0) | JirExpr::ConstLong(0));
        let is_one = |e: &JirExpr| matches!(e, JirExpr::ConstInt(1) | JirExpr::ConstLong(1));
        let is_neg_one = |e: &JirExpr| matches!(e, JirExpr::ConstInt(-1) | JirExpr::ConstLong(-1));

        match op {
            BinaryOp::Add => {
                if is_zero(r) {
                    return Some(l.clone());
                }
                if is_zero(l) {
                    return Some(r.clone());
                }
                if is_int {
                    let le = Self::expand_sym_once(l, sym);
                    let re = Self::expand_sym_once(r, sym);
                    if let Some(mul) = Self::match_shift_add_mul(l, r, true)
                        .or_else(|| Self::match_shift_add_mul(&le, r, true))
                        .or_else(|| Self::match_shift_add_mul(l, &re, true))
                        .or_else(|| Self::match_shift_add_mul(&le, &re, true))
                    {
                        return Some(mul);
                    }
                }
            }
            BinaryOp::Sub => {
                if is_zero(r) {
                    return Some(l.clone());
                }
                if Self::expr_eq(l, r) && Self::is_pure_symbolic(l) {
                    return Some(zero());
                }
                if is_int {
                    let le = Self::expand_sym_once(l, sym);
                    let re = Self::expand_sym_once(r, sym);
                    if let Some(mul) = Self::match_shift_add_mul(l, r, false)
                        .or_else(|| Self::match_shift_add_mul(&le, r, false))
                        .or_else(|| Self::match_shift_add_mul(l, &re, false))
                        .or_else(|| Self::match_shift_add_mul(&le, &re, false))
                    {
                        return Some(mul);
                    }
                }
            }
            BinaryOp::Mul => {
                if is_one(r) {
                    return Some(l.clone());
                }
                if is_one(l) {
                    return Some(r.clone());
                }
                if is_zero(r) || is_zero(l) {
                    return Some(zero());
                }
                if is_neg_one(r) {
                    return Some(JirExpr::Unary {
                        op: UnaryOp::Neg,
                        operand: Box::new(l.clone()),
                        java_type: ty.clone(),
                    });
                }
            }
            BinaryOp::Div => {
                if is_one(r) {
                    return Some(l.clone());
                }
            }
            BinaryOp::Rem => {
                if is_one(r) {
                    return Some(zero());
                }
            }
            BinaryOp::Xor => {
                if is_zero(r) {
                    return Some(l.clone());
                }
                if is_zero(l) {
                    return Some(r.clone());
                }
                if Self::expr_eq(l, r) && Self::is_pure_symbolic(l) {
                    return Some(zero());
                }
            }
            BinaryOp::Or => {
                if is_zero(r) {
                    return Some(l.clone());
                }
                if is_zero(l) {
                    return Some(r.clone());
                }
                if is_neg_one(r) || is_neg_one(l) {
                    return Some(if is_long {
                        JirExpr::ConstLong(-1)
                    } else {
                        JirExpr::ConstInt(-1)
                    });
                }
                if Self::expr_eq(l, r) && Self::is_pure_symbolic(l) {
                    return Some(l.clone());
                }
            }
            BinaryOp::And => {
                if is_zero(r) || is_zero(l) {
                    return Some(zero());
                }
                if is_neg_one(r) {
                    return Some(l.clone());
                }
                if is_neg_one(l) {
                    return Some(r.clone());
                }
                if Self::expr_eq(l, r) && Self::is_pure_symbolic(l) {
                    return Some(l.clone());
                }
                if let (
                    JirExpr::Unary {
                        op: UnaryOp::I2C, ..
                    },
                    JirExpr::ConstInt(0xffff),
                ) = (l, r)
                {
                    return Some(l.clone());
                }
                if let (
                    JirExpr::Binary {
                        op: BinaryOp::And,
                        lhs: inner,
                        rhs: inner_mask,
                        ..
                    },
                    JirExpr::ConstInt(m2),
                ) = (l, r)
                    && let JirExpr::ConstInt(m1) = inner_mask.as_ref()
                {
                    return Some(JirExpr::Binary {
                        op: BinaryOp::And,
                        lhs: inner.clone(),
                        rhs: Box::new(JirExpr::ConstInt(*m1 & *m2)),
                        java_type: ty.clone(),
                    });
                }
            }
            BinaryOp::Shl | BinaryOp::Shr | BinaryOp::UShr => {
                if matches!(r, JirExpr::ConstInt(0)) {
                    return Some(l.clone());
                }
            }
        }
        None
    }

    fn match_shift_add_mul(l: &JirExpr, r: &JirExpr, is_add: bool) -> Option<JirExpr> {
        let decompose = |e: &JirExpr| -> Option<(JirExpr, i32)> {
            match e {
                JirExpr::Binary {
                    op: BinaryOp::Shl,
                    lhs,
                    rhs,
                    ..
                } => {
                    if let JirExpr::ConstInt(k) = rhs.as_ref()
                        && (1..=30).contains(k)
                        && matches!(lhs.as_ref(), JirExpr::Local(_, _))
                    {
                        return Some(((**lhs).clone(), 1i32 << *k));
                    }
                    None
                }
                JirExpr::Local(_, t) if t.is_int_like() => Some((e.clone(), 1)),
                _ => None,
            }
        };
        let (x1, c1) = decompose(l)?;
        let (x2, c2) = decompose(r)?;
        if !Self::expr_eq(&x1, &x2) {
            return None;
        }
        let coeff = if is_add {
            c1.checked_add(c2)?
        } else {
            c1.checked_sub(c2)?
        };
        if coeff <= 2 || coeff == 4 || coeff == 8 {
            return None;
        }
        Some(JirExpr::Binary {
            op: BinaryOp::Mul,
            lhs: Box::new(x1),
            rhs: Box::new(JirExpr::ConstInt(coeff)),
            java_type: JavaType::Int,
        })
    }

    fn match_magic_div_or_rem(expr: &JirExpr, sym: &HashMap<LocalId, JirExpr>) -> Option<JirExpr> {
        match expr {
            JirExpr::Binary {
                op: BinaryOp::Add,
                lhs,
                rhs,
                java_type,
            } if java_type.is_int_like() => {
                let l_exp = Self::expand_sym_deep(lhs, sym, 4);
                let r_exp = Self::expand_sym_deep(rhs, sym, 4);
                Self::match_magic_div_pair(&l_exp, &r_exp)
                    .or_else(|| Self::match_magic_div_pair(&r_exp, &l_exp))
            }
            JirExpr::Binary {
                op: BinaryOp::Sub,
                lhs,
                rhs,
                java_type,
            } if java_type.is_int_like() => {
                let r_exp = Self::expand_sym_deep(rhs, sym, 3);
                if let JirExpr::Binary {
                    op: BinaryOp::Mul,
                    lhs: q_expr,
                    rhs: d_expr,
                    ..
                } = &r_exp
                {
                    let (q_part, d_val) = match (q_expr.as_ref(), d_expr.as_ref()) {
                        (q, JirExpr::ConstInt(d)) if *d > 1 => (q, *d),
                        (JirExpr::ConstInt(d), q) if *d > 1 => (q, *d),
                        _ => return None,
                    };
                    if let JirExpr::Binary {
                        op: BinaryOp::Div,
                        lhs: div_x,
                        rhs: div_d,
                        ..
                    } = q_part
                        && let JirExpr::ConstInt(d2) = div_d.as_ref()
                        && *d2 == d_val
                        && Self::expr_eq(lhs, div_x)
                    {
                        return Some(JirExpr::Binary {
                            op: BinaryOp::Rem,
                            lhs: lhs.clone(),
                            rhs: Box::new(JirExpr::ConstInt(d_val)),
                            java_type: JavaType::Int,
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn match_magic_div_pair(quot_part: &JirExpr, sign_part: &JirExpr) -> Option<JirExpr> {
        let sign_x = match sign_part {
            JirExpr::Binary {
                op: BinaryOp::UShr,
                lhs,
                rhs,
                ..
            } if matches!(rhs.as_ref(), JirExpr::ConstInt(31)) => lhs.as_ref(),
            _ => return None,
        };
        let JirExpr::Unary {
            op: UnaryOp::L2I,
            operand: shifted_box,
            ..
        } = quot_part
        else {
            return None;
        };
        let JirExpr::Binary {
            op: BinaryOp::Shr,
            lhs: mul_box,
            rhs: shift_box,
            ..
        } = shifted_box.as_ref()
        else {
            return None;
        };
        let JirExpr::ConstInt(shift) = shift_box.as_ref() else {
            return None;
        };
        if !(*shift >= 32 && *shift <= 62) {
            return None;
        }
        let JirExpr::Binary {
            op: BinaryOp::Mul,
            lhs: m1,
            rhs: m2,
            ..
        } = mul_box.as_ref()
        else {
            return None;
        };
        let (x_long, magic) = match (m1.as_ref(), m2.as_ref()) {
            (e, JirExpr::ConstLong(m)) if *m > 0 => (e, *m),
            (JirExpr::ConstLong(m), e) if *m > 0 => (e, *m),
            _ => return None,
        };
        let JirExpr::Unary {
            op: UnaryOp::I2L,
            operand: mul_x,
            ..
        } = x_long
        else {
            return None;
        };
        if !Self::expr_eq(mul_x, sign_x) {
            return None;
        }
        let pow = 1u128 << (*shift as u32);
        let m_u = magic as u128;
        let d_u = pow.div_ceil(m_u);
        if !(2..=100_000).contains(&d_u) {
            return None;
        }
        let d = d_u as i32;
        if m_u * d_u < pow || (m_u * d_u - pow) >= (1u128 << ((*shift - 31) as u32)) {
            return None;
        }
        let samples = [
            0,
            1,
            -1,
            d - 1,
            d,
            d + 1,
            -(d - 1),
            -d,
            -(d + 1),
            i32::MAX,
            i32::MIN,
            1234567,
            -1234567,
        ];
        for v in samples {
            let approx = (((v as i64).wrapping_mul(magic) >> *shift) as i32)
                .wrapping_add(((v as u32) >> 31) as i32);
            if approx != v / d {
                return None;
            }
        }
        Some(JirExpr::Binary {
            op: BinaryOp::Div,
            lhs: Box::new(sign_x.clone()),
            rhs: Box::new(JirExpr::ConstInt(d)),
            java_type: JavaType::Int,
        })
    }

    fn optimize_selects_and_booleans(method: &mut JirMethod, stats: &mut OptimizeStats) {
        for blk in method.get_blocks_mut() {
            let mut new_stmts = Vec::with_capacity(blk.get_stmts().len());
            for stmt in blk.get_stmts() {
                if let JirStmt::Assign {
                    dst,
                    expr:
                        JirExpr::Select {
                            lhs,
                            rhs,
                            cmp,
                            true_val,
                            false_val,
                            java_type,
                        },
                } = stmt
                    && let Some(math_stmt) = Self::match_select_math_idiom(
                        *dst, lhs, rhs, *cmp, true_val, false_val, java_type,
                    )
                {
                    new_stmts.push(math_stmt);
                    stats.selects_reduced += 1;
                    continue;
                }
                new_stmts.push(stmt.clone());
            }
            *blk.get_stmts_mut() = new_stmts;

            let maybe_fold = match blk.get_terminator() {
                JirTerminator::CondBranch {
                    lhs: JirExpr::Local(cond_id, _),
                    rhs: JirExpr::ConstInt(0),
                    cmp: bcmp @ (JirCmp::Eq | JirCmp::Ne),
                    true_target,
                    false_target,
                } => Some((*cond_id, *bcmp, *true_target, *false_target)),
                JirTerminator::CondBranch {
                    lhs: JirExpr::ConstInt(0),
                    rhs: JirExpr::Local(cond_id, _),
                    cmp: bcmp @ (JirCmp::Eq | JirCmp::Ne),
                    true_target,
                    false_target,
                } => Some((*cond_id, *bcmp, *true_target, *false_target)),
                _ => None,
            };

            if let Some((cond_id, bcmp, true_target, false_target)) = maybe_fold
                && let Some(JirStmt::Assign {
                    dst,
                    expr:
                        JirExpr::Select {
                            lhs,
                            rhs,
                            cmp: scmp,
                            true_val,
                            false_val,
                            ..
                        },
                }) = blk.get_stmts().last()
                && *dst == cond_id
            {
                let resolved_cmp = match (true_val.as_ref(), false_val.as_ref()) {
                    (JirExpr::ConstInt(1), JirExpr::ConstInt(0)) => Some(if bcmp == JirCmp::Ne {
                        *scmp
                    } else {
                        scmp.invert()
                    }),
                    (JirExpr::ConstInt(0), JirExpr::ConstInt(1)) => Some(if bcmp == JirCmp::Ne {
                        scmp.invert()
                    } else {
                        *scmp
                    }),
                    _ => None,
                };
                if let Some(new_cmp) = resolved_cmp {
                    let new_term = JirTerminator::CondBranch {
                        lhs: (**lhs).clone(),
                        rhs: (**rhs).clone(),
                        cmp: new_cmp,
                        true_target,
                        false_target,
                    };
                    blk.set_terminator(new_term);
                    stats.selects_reduced += 1;
                }
            }
        }
    }

    fn match_select_math_idiom(
        dst: LocalId,
        lhs: &JirExpr,
        rhs: &JirExpr,
        cmp: JirCmp,
        tv: &JirExpr,
        fv: &JirExpr,
        ty: &JavaType,
    ) -> Option<JirStmt> {
        let desc = if ty.is_int_like() {
            "(II)I"
        } else if *ty == JavaType::Long {
            "(JJ)J"
        } else {
            return None;
        };
        let same_order = Self::expr_eq(lhs, tv) && Self::expr_eq(rhs, fv);
        let swap_order = Self::expr_eq(lhs, fv) && Self::expr_eq(rhs, tv);
        if same_order || swap_order {
            let eff_cmp = if same_order { cmp } else { cmp.invert() };
            let name = match eff_cmp {
                JirCmp::Lt | JirCmp::Le => "min",
                JirCmp::Gt | JirCmp::Ge => "max",
                _ => return None,
            };
            return Some(JirStmt::Invoke {
                dst: Some(dst),
                kind: InvokeKind::Static,
                owner: "java/lang/Math".to_string(),
                name: name.to_string(),
                desc: desc.to_string(),
                args: vec![lhs.clone(), rhs.clone()],
                return_type: ty.clone(),
            });
        }
        let abs_desc = if ty.is_int_like() { "(I)I" } else { "(J)J" };
        if matches!(rhs, JirExpr::ConstInt(0) | JirExpr::ConstLong(0)) {
            if matches!(cmp, JirCmp::Lt | JirCmp::Le)
                && Self::expr_eq(lhs, fv)
                && matches!(tv, JirExpr::Unary { op: UnaryOp::Neg, operand, .. } if Self::expr_eq(operand, lhs))
            {
                return Some(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "java/lang/Math".to_string(),
                    name: "abs".to_string(),
                    desc: abs_desc.to_string(),
                    args: vec![lhs.clone()],
                    return_type: ty.clone(),
                });
            }
            if matches!(cmp, JirCmp::Gt | JirCmp::Ge)
                && Self::expr_eq(lhs, tv)
                && matches!(fv, JirExpr::Unary { op: UnaryOp::Neg, operand, .. } if Self::expr_eq(operand, lhs))
            {
                return Some(JirStmt::Invoke {
                    dst: Some(dst),
                    kind: InvokeKind::Static,
                    owner: "java/lang/Math".to_string(),
                    name: "abs".to_string(),
                    desc: abs_desc.to_string(),
                    args: vec![lhs.clone()],
                    return_type: ty.clone(),
                });
            }
        }
        None
    }

    fn recognize_aot_idioms(method: &mut JirMethod, stats: &mut OptimizeStats) {
        for blk in method.get_blocks_mut() {
            let old = std::mem::take(blk.get_stmts_mut());
            let mut out = Vec::with_capacity(old.len());
            let mut fresh_zero_arrays: HashSet<LocalId> = HashSet::new();
            let mut i = 0usize;

            while i < old.len() {
                if let JirStmt::Assign {
                    dst,
                    expr: JirExpr::NewArray { .. },
                } = &old[i]
                {
                    fresh_zero_arrays.insert(*dst);
                    out.push(old[i].clone());
                    i += 1;
                    continue;
                }

                if let JirStmt::StoreArray {
                    array: JirExpr::Local(arr_id, _),
                    index: JirExpr::ConstInt(_),
                    value,
                    ..
                } = &old[i]
                    && fresh_zero_arrays.contains(arr_id)
                    && Self::is_zero_or_null(value)
                {
                    stats.idioms_folded += 1;
                    i += 1;
                    continue;
                }

                if let Some((consumed, folded_stmt)) = Self::try_fold_array_fill(&old[i..]) {
                    out.push(folded_stmt);
                    stats.idioms_folded += consumed;
                    i += consumed;
                    continue;
                }

                if let Some((consumed, folded_stmt)) = Self::try_fold_array_copy(&old[i..]) {
                    out.push(folded_stmt);
                    stats.idioms_folded += consumed;
                    i += consumed;
                    continue;
                }

                match &old[i] {
                    JirStmt::Assign { dst, .. }
                    | JirStmt::StringConcat { dst, .. }
                    | JirStmt::Invoke { dst: Some(dst), .. }
                    | JirStmt::NewInstance { dst: Some(dst), .. } => {
                        fresh_zero_arrays.remove(dst);
                    }
                    JirStmt::StoreArray {
                        array: JirExpr::Local(arr_id, _),
                        ..
                    } => {
                        fresh_zero_arrays.remove(arr_id);
                    }
                    JirStmt::Invoke { .. } => {
                        fresh_zero_arrays.clear();
                    }
                    _ => {}
                }
                out.push(old[i].clone());
                i += 1;
            }
            *blk.get_stmts_mut() = out;
        }
    }

    fn try_fold_array_fill(slice: &[JirStmt]) -> Option<(usize, JirStmt)> {
        let JirStmt::StoreArray {
            array: JirExpr::Local(arr_id, arr_ty),
            index: JirExpr::ConstInt(start_idx),
            elem_type,
            value,
        } = slice.first()?
        else {
            return None;
        };
        if !Self::is_simple_const(value) || *start_idx < 0 {
            return None;
        }
        let fill_desc = match elem_type {
            JavaType::Int => "([IIII)V",
            JavaType::Byte => "([BIIB)V",
            JavaType::Char => "([CIIC)V",
            JavaType::Short => "([SIIS)V",
            JavaType::Long => "([JIIJ)V",
            JavaType::Float => "([FIIF)V",
            JavaType::Double => "([DIID)V",
            _ => return None,
        };
        let mut count = 1usize;
        while count < slice.len() {
            if let JirStmt::StoreArray {
                array: JirExpr::Local(a2, _),
                index: JirExpr::ConstInt(idx2),
                elem_type: et2,
                value: v2,
            } = &slice[count]
                && a2 == arr_id
                && et2 == elem_type
                && *idx2 == *start_idx + count as i32
                && Self::expr_eq(value, v2)
            {
                count += 1;
                continue;
            }
            break;
        }
        if count < 6 {
            return None;
        }
        Some((
            count,
            JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Static,
                owner: "java/util/Arrays".to_string(),
                name: "fill".to_string(),
                desc: fill_desc.to_string(),
                args: vec![
                    JirExpr::Local(*arr_id, arr_ty.clone()),
                    JirExpr::ConstInt(*start_idx),
                    JirExpr::ConstInt(*start_idx + count as i32),
                    value.clone(),
                ],
                return_type: JavaType::Void,
            },
        ))
    }

    fn try_fold_array_copy(slice: &[JirStmt]) -> Option<(usize, JirStmt)> {
        let JirStmt::StoreArray {
            array: JirExpr::Local(dst_id, dst_ty),
            index: JirExpr::ConstInt(dst_start),
            elem_type,
            value:
                JirExpr::LoadArray {
                    array: src_arr_box,
                    index: src_idx_box,
                    elem_type: src_elem,
                },
        } = slice.first()?
        else {
            return None;
        };
        let JirExpr::Local(src_id, src_ty) = src_arr_box.as_ref() else {
            return None;
        };
        let JirExpr::ConstInt(src_start) = src_idx_box.as_ref() else {
            return None;
        };
        if dst_id == src_id || elem_type != src_elem || *dst_start < 0 || *src_start < 0 {
            return None;
        }
        let mut count = 1usize;
        while count < slice.len() {
            if let JirStmt::StoreArray {
                array: JirExpr::Local(d2, _),
                index: JirExpr::ConstInt(di2),
                elem_type: de2,
                value:
                    JirExpr::LoadArray {
                        array: s2_box,
                        index: si2_box,
                        elem_type: se2,
                    },
            } = &slice[count]
                && d2 == dst_id
                && de2 == elem_type
                && se2 == elem_type
                && *di2 == *dst_start + count as i32
                && matches!(s2_box.as_ref(), JirExpr::Local(sid, _) if sid == src_id)
                && matches!(si2_box.as_ref(), JirExpr::ConstInt(si) if *si == *src_start + count as i32)
            {
                count += 1;
                continue;
            }
            break;
        }
        if count < 4 {
            return None;
        }
        Some((
            count,
            JirStmt::Invoke {
                dst: None,
                kind: InvokeKind::Static,
                owner: "java/lang/System".to_string(),
                name: "arraycopy".to_string(),
                desc: "(Ljava/lang/Object;ILjava/lang/Object;II)V".to_string(),
                args: vec![
                    JirExpr::Local(*src_id, src_ty.clone()),
                    JirExpr::ConstInt(*src_start),
                    JirExpr::Local(*dst_id, dst_ty.clone()),
                    JirExpr::ConstInt(*dst_start),
                    JirExpr::ConstInt(count as i32),
                ],
                return_type: JavaType::Void,
            },
        ))
    }

    fn pair_new_object_and_init(
        method: &mut JirMethod,
        known_app_ctors: Option<&HashSet<(String, String)>>,
        known_classes: Option<&HashSet<String>>,
        jdk: &JdkSymbols,
        stats: &mut OptimizeStats,
    ) {
        for blk in method.get_blocks_mut() {
            let stmts = blk.get_stmts();
            if stmts.len() < 2 {
                continue;
            }
            let mut remove_indices: HashSet<usize> = HashSet::new();
            let mut replace_with: HashMap<usize, JirStmt> = HashMap::new();

            for (i, stmt) in stmts.iter().enumerate() {
                let JirStmt::Assign {
                    dst: alloc_id,
                    expr: JirExpr::NewObject(cls),
                } = stmt
                else {
                    continue;
                };
                for (j, candidate) in stmts.iter().enumerate().skip(i + 1).take(11) {
                    match candidate {
                        JirStmt::Invoke {
                            dst: None,
                            kind: InvokeKind::Special,
                            owner,
                            name,
                            desc,
                            args,
                            ..
                        } if owner == cls
                            && name == "<init>"
                            && args.first().is_some_and(
                                |a| matches!(a, JirExpr::Local(id, _) if id == alloc_id),
                            ) =>
                        {
                            let app_allowed = if let Some(ctors) = known_app_ctors {
                                ctors.contains(&(cls.clone(), desc.clone()))
                            } else if let Some(classes) = known_classes {
                                classes.contains(cls) && desc != "()V"
                            } else {
                                false
                            };
                            if (app_allowed || jdk.has_constructor_descriptor(cls, desc))
                                && !args[1..]
                                    .iter()
                                    .any(|a| Self::expr_uses_local(a, *alloc_id))
                            {
                                let init_args = args[1..].to_vec();
                                replace_with.insert(
                                    j,
                                    JirStmt::NewInstance {
                                        dst: Some(*alloc_id),
                                        class_name: cls.clone(),
                                        desc: desc.clone(),
                                        args: init_args,
                                    },
                                );
                                remove_indices.insert(i);
                                stats.ctors_paired += 1;
                            }
                            break;
                        }
                        other => {
                            if Self::stmt_uses_local(other, *alloc_id)
                                || other.defined_local() == Some(*alloc_id)
                            {
                                break;
                            }
                        }
                    }
                }
            }

            if !remove_indices.is_empty() {
                let old = std::mem::take(blk.get_stmts_mut());
                let mut next = Vec::with_capacity(old.len() - remove_indices.len());
                for (idx, stmt) in old.into_iter().enumerate() {
                    if remove_indices.contains(&idx) {
                        continue;
                    }
                    if let Some(rep) = replace_with.remove(&idx) {
                        next.push(rep);
                    } else {
                        next.push(stmt);
                    }
                }
                *blk.get_stmts_mut() = next;
            }
        }
    }

    fn refine_types_and_elide_casts(method: &mut JirMethod, stats: &mut OptimizeStats) {
        let obj_ty = JavaType::Object("java/lang/Object".to_string());
        let mut candidate_locals: HashSet<LocalId> = HashSet::new();
        for loc in method.get_locals() {
            if !loc.is_param() && *loc.get_java_type() == obj_ty {
                candidate_locals.insert(loc.get_id());
            }
        }
        for blk in method.get_blocks() {
            if let Some(cid) = blk.get_exception_catch_local() {
                candidate_locals.remove(&cid);
            }
        }

        if !candidate_locals.is_empty() {
            let mut def_types: HashMap<LocalId, Option<JavaType>> = HashMap::new();
            for blk in method.get_blocks() {
                for stmt in blk.get_stmts() {
                    let (dst, produced) = match stmt {
                        JirStmt::Assign { dst, expr } => (*dst, expr.get_type()),
                        JirStmt::Invoke {
                            dst: Some(dst),
                            return_type,
                            ..
                        } => (*dst, return_type.clone()),
                        JirStmt::NewInstance {
                            dst: Some(dst),
                            class_name,
                            ..
                        } => (*dst, JavaType::Object(class_name.clone())),
                        JirStmt::StringConcat { dst, .. } => {
                            (*dst, JavaType::Object("java/lang/String".to_string()))
                        }
                        _ => continue,
                    };
                    if !candidate_locals.contains(&dst) {
                        continue;
                    }
                    if matches!(produced, JavaType::Null) {
                        continue;
                    }
                    let entry = def_types.entry(dst).or_insert(None);
                    if !produced.is_reference() || produced == obj_ty {
                        candidate_locals.remove(&dst);
                        continue;
                    }
                    match entry {
                        None => *entry = Some(produced),
                        Some(prev) if *prev == produced => {}
                        Some(_) => {
                            candidate_locals.remove(&dst);
                        }
                    }
                }
            }

            let mut upgrades: HashMap<LocalId, JavaType> = HashMap::new();
            for id in candidate_locals {
                if let Some(Some(concrete)) = def_types.get(&id) {
                    upgrades.insert(id, concrete.clone());
                }
            }

            if !upgrades.is_empty() {
                stats.locals_refined += upgrades.len();
                for loc in method.get_locals_mut() {
                    if let Some(new_ty) = upgrades.get(&loc.get_id()) {
                        *loc = JirLocal::new(
                            loc.get_id(),
                            loc.get_name().to_string(),
                            new_ty.clone(),
                            loc.is_param(),
                        );
                    }
                }
                for blk in method.get_blocks_mut() {
                    for stmt in blk.get_stmts_mut() {
                        Self::update_local_types_stmt(stmt, &upgrades);
                    }
                    let mut term = blk.get_terminator().clone();
                    Self::update_local_types_term(&mut term, &upgrades);
                    blk.set_terminator(term);
                }
            }
        }

        for blk in method.get_blocks_mut() {
            let mut active_casts: HashSet<(LocalId, String)> = HashSet::new();
            for stmt in blk.get_stmts_mut() {
                Self::elide_casts_stmt(stmt, &mut active_casts, stats);
            }
            let mut term = blk.get_terminator().clone();
            Self::elide_casts_term(&mut term, &active_casts, stats);
            blk.set_terminator(term);
        }
    }

    fn elide_casts_expr(
        expr: &mut JirExpr,
        active_casts: &mut HashSet<(LocalId, String)>,
        stats: &mut OptimizeStats,
    ) {
        match expr {
            JirExpr::CheckCast {
                expr: inner,
                class_name,
                ..
            } => {
                Self::elide_casts_expr(inner, active_casts, stats);
                let inner_ty = inner.get_type();
                let redundant_by_type = *class_name == "java/lang/Object"
                    || inner_ty == JavaType::Null
                    || (inner_ty.is_reference() && inner_ty.get_internal_name() == *class_name);
                let redundant_by_dom = matches!(
                    inner.as_ref(),
                    JirExpr::Local(id, _) if active_casts.contains(&(*id, class_name.clone()))
                );
                if redundant_by_type || redundant_by_dom {
                    stats.casts_elided += 1;
                    let replacement = (**inner).clone();
                    *expr = replacement;
                } else if let JirExpr::Local(id, _) = inner.as_ref() {
                    active_casts.insert((*id, class_name.clone()));
                }
            }
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::elide_casts_expr(object, active_casts, stats),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                Self::elide_casts_expr(array, active_casts, stats);
                Self::elide_casts_expr(index, active_casts, stats);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::elide_casts_expr(lhs, active_casts, stats);
                Self::elide_casts_expr(rhs, active_casts, stats);
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::elide_casts_expr(lhs, active_casts, stats);
                Self::elide_casts_expr(rhs, active_casts, stats);
                let mut t_casts = active_casts.clone();
                Self::elide_casts_expr(true_val, &mut t_casts, stats);
                let mut f_casts = active_casts.clone();
                Self::elide_casts_expr(false_val, &mut f_casts, stats);
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. } => {
                for a in captured_args {
                    Self::elide_casts_expr(a, active_casts, stats);
                }
            }
            _ => {}
        }
    }

    fn elide_casts_stmt(
        stmt: &mut JirStmt,
        active_casts: &mut HashSet<(LocalId, String)>,
        stats: &mut OptimizeStats,
    ) {
        match stmt {
            JirStmt::Assign { dst, expr } => {
                Self::elide_casts_expr(expr, active_casts, stats);
                let d = *dst;
                active_casts.retain(|(id, _)| *id != d);
            }
            JirStmt::StoreStatic { value, .. } => {
                Self::elide_casts_expr(value, active_casts, stats);
            }
            JirStmt::StoreField { object, value, .. } => {
                Self::elide_casts_expr(object, active_casts, stats);
                Self::elide_casts_expr(value, active_casts, stats);
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                Self::elide_casts_expr(array, active_casts, stats);
                Self::elide_casts_expr(index, active_casts, stats);
                Self::elide_casts_expr(value, active_casts, stats);
            }
            JirStmt::Invoke { dst, args, .. } | JirStmt::NewInstance { dst, args, .. } => {
                for a in args {
                    Self::elide_casts_expr(a, active_casts, stats);
                }
                if let Some(d) = *dst {
                    active_casts.retain(|(id, _)| *id != d);
                }
            }
            JirStmt::StringConcat { dst, args, .. } => {
                for a in args {
                    Self::elide_casts_expr(a, active_casts, stats);
                }
                let d = *dst;
                active_casts.retain(|(id, _)| *id != d);
            }
            JirStmt::DiagnosticStub { .. } => {}
        }
    }

    fn elide_casts_term(
        term: &mut JirTerminator,
        active_casts: &HashSet<(LocalId, String)>,
        stats: &mut OptimizeStats,
    ) {
        let mut copy = active_casts.clone();
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::elide_casts_expr(lhs, &mut copy, stats);
                Self::elide_casts_expr(rhs, &mut copy, stats);
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::elide_casts_expr(e, &mut copy, stats);
            }
            JirTerminator::TableSwitch { index, .. } => {
                Self::elide_casts_expr(index, &mut copy, stats);
            }
            JirTerminator::LookupSwitch { key, .. } => {
                Self::elide_casts_expr(key, &mut copy, stats);
            }
            _ => {}
        }
    }

    fn update_local_types_expr(expr: &mut JirExpr, upgrades: &HashMap<LocalId, JavaType>) {
        match expr {
            JirExpr::Local(id, ty) => {
                if let Some(new_ty) = upgrades.get(id) {
                    *ty = new_ty.clone();
                }
            }
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::update_local_types_expr(object, upgrades),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => {
                Self::update_local_types_expr(array, upgrades);
                Self::update_local_types_expr(index, upgrades);
            }
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::update_local_types_expr(lhs, upgrades);
                Self::update_local_types_expr(rhs, upgrades);
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::update_local_types_expr(lhs, upgrades);
                Self::update_local_types_expr(rhs, upgrades);
                Self::update_local_types_expr(true_val, upgrades);
                Self::update_local_types_expr(false_val, upgrades);
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => {
                for a in captured_args {
                    Self::update_local_types_expr(a, upgrades);
                }
            }
            _ => {}
        }
    }

    fn update_local_types_stmt(stmt: &mut JirStmt, upgrades: &HashMap<LocalId, JavaType>) {
        match stmt {
            JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                Self::update_local_types_expr(expr, upgrades);
            }
            JirStmt::StoreField { object, value, .. } => {
                Self::update_local_types_expr(object, upgrades);
                Self::update_local_types_expr(value, upgrades);
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                Self::update_local_types_expr(array, upgrades);
                Self::update_local_types_expr(index, upgrades);
                Self::update_local_types_expr(value, upgrades);
            }
            JirStmt::Invoke { args, .. }
            | JirStmt::NewInstance { args, .. }
            | JirStmt::StringConcat { args, .. } => {
                for a in args {
                    Self::update_local_types_expr(a, upgrades);
                }
            }
            JirStmt::DiagnosticStub { .. } => {}
        }
    }

    fn update_local_types_term(term: &mut JirTerminator, upgrades: &HashMap<LocalId, JavaType>) {
        match term {
            JirTerminator::CondBranch { lhs, rhs, .. } => {
                Self::update_local_types_expr(lhs, upgrades);
                Self::update_local_types_expr(rhs, upgrades);
            }
            JirTerminator::Return(Some(e)) | JirTerminator::Rethrow(e) => {
                Self::update_local_types_expr(e, upgrades);
            }
            JirTerminator::TableSwitch { index, .. } => {
                Self::update_local_types_expr(index, upgrades);
            }
            JirTerminator::LookupSwitch { key, .. } => {
                Self::update_local_types_expr(key, upgrades);
            }
            _ => {}
        }
    }

    fn fold_const_unary(op: UnaryOp, operand: &JirExpr, ty: &JavaType) -> Option<JirExpr> {
        match (op, operand) {
            (UnaryOp::Neg, JirExpr::ConstInt(v)) if ty.is_int_like() => {
                Some(JirExpr::ConstInt(v.wrapping_neg()))
            }
            (UnaryOp::Neg, JirExpr::ConstLong(v)) => Some(JirExpr::ConstLong(v.wrapping_neg())),
            (UnaryOp::Neg, JirExpr::ConstDouble(v)) => Some(JirExpr::ConstDouble(-v)),
            (UnaryOp::Neg, JirExpr::ConstFloat(v)) => Some(JirExpr::ConstFloat(-v)),
            (UnaryOp::BitNot, JirExpr::ConstInt(v)) => Some(JirExpr::ConstInt(!v)),
            (UnaryOp::BitNot, JirExpr::ConstLong(v)) => Some(JirExpr::ConstLong(!v)),
            (UnaryOp::I2L, JirExpr::ConstInt(v)) => Some(JirExpr::ConstLong(*v as i64)),
            (UnaryOp::U32ToL, JirExpr::ConstInt(v)) => Some(JirExpr::ConstLong(*v as u32 as i64)),
            (UnaryOp::L2I, JirExpr::ConstLong(v)) => Some(JirExpr::ConstInt(*v as i32)),
            (UnaryOp::I2B, JirExpr::ConstInt(v)) => Some(JirExpr::ConstInt(*v as i8 as i32)),
            (UnaryOp::I2S, JirExpr::ConstInt(v)) => Some(JirExpr::ConstInt(*v as i16 as i32)),
            (UnaryOp::I2C, JirExpr::ConstInt(v)) => Some(JirExpr::ConstInt(*v as u16 as i32)),
            (UnaryOp::I2D, JirExpr::ConstInt(v)) => Some(JirExpr::ConstDouble(*v as f64)),
            (UnaryOp::I2F, JirExpr::ConstInt(v)) => Some(JirExpr::ConstFloat(*v as f32)),
            (UnaryOp::L2D, JirExpr::ConstLong(v)) => Some(JirExpr::ConstDouble(*v as f64)),
            (UnaryOp::L2F, JirExpr::ConstLong(v)) => Some(JirExpr::ConstFloat(*v as f32)),
            _ => None,
        }
    }

    fn fold_const_binary(
        op: BinaryOp,
        lhs: &JirExpr,
        rhs: &JirExpr,
        ty: &JavaType,
    ) -> Option<JirExpr> {
        if ty.is_int_like() {
            let (JirExpr::ConstInt(a), JirExpr::ConstInt(b)) = (lhs, rhs) else {
                return None;
            };
            let res = match op {
                BinaryOp::Add => a.wrapping_add(*b),
                BinaryOp::Sub => a.wrapping_sub(*b),
                BinaryOp::Mul => a.wrapping_mul(*b),
                BinaryOp::Div if *b != 0 => a.wrapping_div(*b),
                BinaryOp::Rem if *b != 0 => a.wrapping_rem(*b),
                BinaryOp::And => a & b,
                BinaryOp::Or => a | b,
                BinaryOp::Xor => a ^ b,
                BinaryOp::Shl => a.wrapping_shl((*b as u32) & 31),
                BinaryOp::Shr => a.wrapping_shr((*b as u32) & 31),
                BinaryOp::UShr => ((*a as u32).wrapping_shr((*b as u32) & 31)) as i32,
                _ => return None,
            };
            return Some(JirExpr::ConstInt(res));
        }
        if *ty == JavaType::Long {
            if let (JirExpr::ConstLong(a), JirExpr::ConstInt(s)) = (lhs, rhs) {
                let res = match op {
                    BinaryOp::Shl => a.wrapping_shl((*s as u32) & 63),
                    BinaryOp::Shr => a.wrapping_shr((*s as u32) & 63),
                    BinaryOp::UShr => ((*a as u64).wrapping_shr((*s as u32) & 63)) as i64,
                    _ => return None,
                };
                return Some(JirExpr::ConstLong(res));
            }
            let (JirExpr::ConstLong(a), JirExpr::ConstLong(b)) = (lhs, rhs) else {
                return None;
            };
            let res = match op {
                BinaryOp::Add => a.wrapping_add(*b),
                BinaryOp::Sub => a.wrapping_sub(*b),
                BinaryOp::Mul => a.wrapping_mul(*b),
                BinaryOp::Div if *b != 0 => a.wrapping_div(*b),
                BinaryOp::Rem if *b != 0 => a.wrapping_rem(*b),
                BinaryOp::And => a & b,
                BinaryOp::Or => a | b,
                BinaryOp::Xor => a ^ b,
                _ => return None,
            };
            return Some(JirExpr::ConstLong(res));
        }
        None
    }

    fn eval_cmp_i32(a: i32, b: i32, cmp: JirCmp) -> bool {
        match cmp {
            JirCmp::Eq => a == b,
            JirCmp::Ne => a != b,
            JirCmp::Lt => a < b,
            JirCmp::Le => a <= b,
            JirCmp::Gt => a > b,
            JirCmp::Ge => a >= b,
            JirCmp::UnsignedLt => (a as u32) < (b as u32),
            JirCmp::UnsignedLe => (a as u32) <= (b as u32),
            JirCmp::UnsignedGt => (a as u32) > (b as u32),
            JirCmp::UnsignedGe => (a as u32) >= (b as u32),
        }
    }

    fn expand_sym_once(expr: &JirExpr, sym: &HashMap<LocalId, JirExpr>) -> JirExpr {
        if let JirExpr::Local(id, _) = expr
            && let Some(def) = sym.get(id)
        {
            return def.clone();
        }
        expr.clone()
    }

    fn expand_sym_deep(expr: &JirExpr, sym: &HashMap<LocalId, JirExpr>, depth: usize) -> JirExpr {
        if depth == 0 {
            return expr.clone();
        }
        match expr {
            JirExpr::Local(id, _) => {
                if let Some(def) = sym.get(id) {
                    Self::expand_sym_deep(def, sym, depth - 1)
                } else {
                    expr.clone()
                }
            }
            JirExpr::Unary {
                op,
                operand,
                java_type,
            } => JirExpr::Unary {
                op: *op,
                operand: Box::new(Self::expand_sym_deep(operand, sym, depth)),
                java_type: java_type.clone(),
            },
            JirExpr::Binary {
                op,
                lhs,
                rhs,
                java_type,
            } => JirExpr::Binary {
                op: *op,
                lhs: Box::new(Self::expand_sym_deep(lhs, sym, depth)),
                rhs: Box::new(Self::expand_sym_deep(rhs, sym, depth)),
                java_type: java_type.clone(),
            },
            _ => expr.clone(),
        }
    }

    fn subst_local_in_expr(
        expr: &JirExpr,
        target: LocalId,
        replacement: Option<&JirExpr>,
    ) -> Option<JirExpr> {
        let rep = replacement?;
        match expr {
            JirExpr::Local(id, _) if *id == target => Some(rep.clone()),
            JirExpr::Unary {
                op,
                operand,
                java_type,
            } => Some(JirExpr::Unary {
                op: *op,
                operand: Box::new(Self::subst_local_in_expr(operand, target, Some(rep))?),
                java_type: java_type.clone(),
            }),
            JirExpr::Binary {
                op,
                lhs,
                rhs,
                java_type,
            } => Some(JirExpr::Binary {
                op: *op,
                lhs: Box::new(Self::subst_local_in_expr(lhs, target, Some(rep))?),
                rhs: Box::new(Self::subst_local_in_expr(rhs, target, Some(rep))?),
                java_type: java_type.clone(),
            }),
            _ => Some(expr.clone()),
        }
    }

    fn record_sym_deps(
        expr: &JirExpr,
        owner: LocalId,
        sym_deps: &mut HashMap<LocalId, Vec<LocalId>>,
    ) {
        match expr {
            JirExpr::Local(id, _) => {
                sym_deps.entry(*id).or_default().push(owner);
            }
            JirExpr::Unary { operand, .. } => Self::record_sym_deps(operand, owner, sym_deps),
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::record_sym_deps(lhs, owner, sym_deps);
                Self::record_sym_deps(rhs, owner, sym_deps);
            }
            _ => {}
        }
    }

    fn invalidate_sym(
        sym: &mut HashMap<LocalId, JirExpr>,
        sym_deps: &mut HashMap<LocalId, Vec<LocalId>>,
        written: LocalId,
    ) {
        sym.remove(&written);
        if let Some(dependents) = sym_deps.remove(&written) {
            for dep in dependents {
                if sym
                    .get(&dep)
                    .is_some_and(|e| Self::expr_uses_local(e, written))
                {
                    sym.remove(&dep);
                }
            }
        }
    }

    fn is_simple_const(expr: &JirExpr) -> bool {
        matches!(
            expr,
            JirExpr::ConstInt(_)
                | JirExpr::ConstLong(_)
                | JirExpr::ConstFloat(_)
                | JirExpr::ConstDouble(_)
                | JirExpr::ConstNull
                | JirExpr::ConstString(_)
                | JirExpr::ConstClass(_)
        )
    }

    fn is_zero_or_null(expr: &JirExpr) -> bool {
        match expr {
            JirExpr::ConstInt(0) | JirExpr::ConstLong(0) | JirExpr::ConstNull => true,
            JirExpr::ConstFloat(f) => f.to_bits() == 0,
            JirExpr::ConstDouble(d) => d.to_bits() == 0,
            _ => false,
        }
    }

    fn const_matches_type(c: &JirExpr, expected: &JavaType) -> bool {
        match c {
            JirExpr::ConstInt(_) => expected.is_int_like(),
            JirExpr::ConstLong(_) => *expected == JavaType::Long,
            JirExpr::ConstFloat(_) => *expected == JavaType::Float,
            JirExpr::ConstDouble(_) => *expected == JavaType::Double,
            JirExpr::ConstNull => expected.is_reference(),
            JirExpr::ConstString(_) => {
                *expected == JavaType::Object("java/lang/String".to_string())
                    || *expected == JavaType::Object("java/lang/Object".to_string())
            }
            JirExpr::ConstClass(_) => {
                *expected == JavaType::Object("java/lang/Class".to_string())
                    || *expected == JavaType::Object("java/lang/Object".to_string())
            }
            _ => false,
        }
    }

    fn is_pure_symbolic(expr: &JirExpr) -> bool {
        match expr {
            JirExpr::Local(_, _)
            | JirExpr::ConstInt(_)
            | JirExpr::ConstLong(_)
            | JirExpr::ConstFloat(_)
            | JirExpr::ConstDouble(_)
            | JirExpr::ConstNull
            | JirExpr::ConstString(_)
            | JirExpr::ConstClass(_) => true,
            JirExpr::Unary { operand, .. } => Self::is_pure_symbolic(operand),
            JirExpr::Binary { op, lhs, rhs, .. } => {
                let safe_div = matches!(op, BinaryOp::Div | BinaryOp::Rem)
                    && matches!(rhs.as_ref(), JirExpr::ConstInt(d) if *d != 0);
                (!matches!(op, BinaryOp::Div | BinaryOp::Rem) || safe_div)
                    && Self::is_pure_symbolic(lhs)
                    && Self::is_pure_symbolic(rhs)
            }
            _ => false,
        }
    }

    fn expr_depth(expr: &JirExpr) -> usize {
        match expr {
            JirExpr::Unary { operand, .. }
            | JirExpr::ArrayLength(operand)
            | JirExpr::StringUtf16Bytes(operand)
            | JirExpr::LoadField {
                object: operand, ..
            }
            | JirExpr::NewArray {
                length: operand, ..
            }
            | JirExpr::InstanceOf { expr: operand, .. }
            | JirExpr::CheckCast { expr: operand, .. } => 1 + Self::expr_depth(operand),
            JirExpr::Binary { lhs, rhs, .. }
            | JirExpr::LoadArray {
                array: lhs,
                index: rhs,
                ..
            }
            | JirExpr::LoadUtf16CharLE {
                byte_array: lhs,
                byte_index: rhs,
            } => 1 + Self::expr_depth(lhs).max(Self::expr_depth(rhs)),
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                1 + Self::expr_depth(lhs)
                    .max(Self::expr_depth(rhs))
                    .max(Self::expr_depth(true_val))
                    .max(Self::expr_depth(false_val))
            }
            _ => 1,
        }
    }

    pub(crate) fn expr_eq(a: &JirExpr, b: &JirExpr) -> bool {
        match (a, b) {
            (JirExpr::Local(i1, t1), JirExpr::Local(i2, t2)) => i1 == i2 && t1 == t2,
            (JirExpr::ConstInt(x), JirExpr::ConstInt(y)) => x == y,
            (JirExpr::ConstLong(x), JirExpr::ConstLong(y)) => x == y,
            (JirExpr::ConstFloat(x), JirExpr::ConstFloat(y)) => x.to_bits() == y.to_bits(),
            (JirExpr::ConstDouble(x), JirExpr::ConstDouble(y)) => x.to_bits() == y.to_bits(),
            (JirExpr::ConstNull, JirExpr::ConstNull) => true,
            (JirExpr::ConstString(x), JirExpr::ConstString(y)) => x == y,
            (JirExpr::ConstClass(x), JirExpr::ConstClass(y)) => x == y,
            (
                JirExpr::Unary {
                    op: o1,
                    operand: e1,
                    java_type: t1,
                },
                JirExpr::Unary {
                    op: o2,
                    operand: e2,
                    java_type: t2,
                },
            ) => o1 == o2 && t1 == t2 && Self::expr_eq(e1, e2),
            (
                JirExpr::Binary {
                    op: o1,
                    lhs: l1,
                    rhs: r1,
                    java_type: t1,
                },
                JirExpr::Binary {
                    op: o2,
                    lhs: l2,
                    rhs: r2,
                    java_type: t2,
                },
            ) => o1 == o2 && t1 == t2 && Self::expr_eq(l1, l2) && Self::expr_eq(r1, r2),
            _ => false,
        }
    }

    pub(crate) fn expr_uses_local(expr: &JirExpr, target: LocalId) -> bool {
        match expr {
            JirExpr::Local(id, _) => *id == target,
            JirExpr::LoadField { object, .. }
            | JirExpr::ArrayLength(object)
            | JirExpr::StringUtf16Bytes(object)
            | JirExpr::NewArray { length: object, .. }
            | JirExpr::InstanceOf { expr: object, .. }
            | JirExpr::CheckCast { expr: object, .. }
            | JirExpr::Unary {
                operand: object, ..
            } => Self::expr_uses_local(object, target),
            JirExpr::LoadArray { array, index, .. }
            | JirExpr::LoadUtf16CharLE {
                byte_array: array,
                byte_index: index,
            } => Self::expr_uses_local(array, target) || Self::expr_uses_local(index, target),
            JirExpr::Binary { lhs, rhs, .. } => {
                Self::expr_uses_local(lhs, target) || Self::expr_uses_local(rhs, target)
            }
            JirExpr::Select {
                lhs,
                rhs,
                true_val,
                false_val,
                ..
            } => {
                Self::expr_uses_local(lhs, target)
                    || Self::expr_uses_local(rhs, target)
                    || Self::expr_uses_local(true_val, target)
                    || Self::expr_uses_local(false_val, target)
            }
            JirExpr::InvokeDynamicLambda { captured_args, .. }
            | JirExpr::Invoke {
                args: captured_args,
                ..
            } => captured_args
                .iter()
                .any(|a| Self::expr_uses_local(a, target)),
            _ => false,
        }
    }

    fn stmt_uses_local(stmt: &JirStmt, target: LocalId) -> bool {
        match stmt {
            JirStmt::Assign { expr, .. } | JirStmt::StoreStatic { value: expr, .. } => {
                Self::expr_uses_local(expr, target)
            }
            JirStmt::StoreField { object, value, .. } => {
                Self::expr_uses_local(object, target) || Self::expr_uses_local(value, target)
            }
            JirStmt::StoreArray {
                array,
                index,
                value,
                ..
            } => {
                Self::expr_uses_local(array, target)
                    || Self::expr_uses_local(index, target)
                    || Self::expr_uses_local(value, target)
            }
            JirStmt::Invoke { args, .. }
            | JirStmt::NewInstance { args, .. }
            | JirStmt::StringConcat { args, .. } => {
                args.iter().any(|a| Self::expr_uses_local(a, target))
            }
            JirStmt::DiagnosticStub { .. } => false,
        }
    }
}
