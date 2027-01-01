use super::*;
use std::cmp::Reverse;

// The order is also the preference for a single argument. A stored reference
// is stronger evidence than a local of the right type elsewhere in the CFG.
// A zero can be a real argument or a side effect of initialization.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Fit {
    Zero,
    AnyLocal,
    NarrowedField,
    AssignableLocal,
    Scalar,
    ExactLocal,
    AnyField,
    AssignableField,
    ExactField,
}

// Prefer overloads that explain more typed stores. Locals can supply missing
// values, but a longer overload cannot win just by consuming more locals.
#[derive(Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Rank {
    references: usize,
    exact: usize,
    specific: usize,
    scalars: usize,
    best: Option<Fit>,
    speculative: Reverse<usize>,
}

impl Rank {
    fn record(&mut self, fit: Fit) {
        self.best = self.best.max(Some(fit));
        match fit {
            Fit::ExactField | Fit::AssignableField | Fit::AnyField => {
                self.references += 1;
                self.exact += usize::from(fit == Fit::ExactField);
                self.specific += usize::from(fit != Fit::AnyField);
            }
            Fit::Scalar => self.scalars += 1,
            _ => self.speculative.0 += 1,
        }
    }
}

impl Recovery<'_> {
    pub(super) fn match_call<'s>(
        &self,
        sig: &'s JdkMethodSig,
        values: &[Evidence],
    ) -> Option<Choice<'s>> {
        let receiver = (sig.get_name() != "<init>" && !sig.is_static())
            .then(|| JavaType::Object(sig.get_owner().into()));
        let params: Vec<_> = receiver.iter().chain(sig.get_params()).collect();
        let mut candidates = Vec::with_capacity(params.len());
        for (pos, p) in params.iter().enumerate() {
            let options: Vec<_> = values
                .iter()
                .enumerate()
                .filter_map(|(i, v)| self.quality(v, p).map(|fit| (i, fit)))
                .collect();
            if options.is_empty() {
                return None;
            }
            candidates.push((pos, options));
        }
        // Reserve constrained arguments first. For (Object, String), a String
        // capture may be the only way to fill the second position.
        candidates.sort_by_key(|(pos, opts)| {
            let wide = matches!(params[*pos], JavaType::Object(t) if t == "java/lang/Object");
            (
                wide,
                opts.len(),
                Reverse(opts.iter().map(|(_, f)| *f).max()),
            )
        });
        let mut inputs = vec![0; params.len()];
        let mut taken = vec![false; values.len()];
        let mut score = Rank::default();
        for (pos, options) in candidates {
            let (idx, fit) = options
                .into_iter()
                .filter(|(i, _)| !taken[*i])
                .max_by_key(|(i, fit)| (*fit, Reverse(*i)))?;
            inputs[pos] = idx;
            taken[idx] = true;
            score.record(fit);
        }
        // Equal adjacent parameters follow field order, including zeroes.
        for idx in 1..inputs.len() {
            let mut j = idx;
            while j > 0
                && params[j] == params[j - 1]
                && values[inputs[j]].field.is_some()
                && values[inputs[j - 1]].field.is_some()
                && inputs[j] < inputs[j - 1]
            {
                inputs.swap(j, j - 1);
                j -= 1;
            }
        }
        Some(Choice { sig, inputs, score })
    }

    fn quality(&self, v: &Evidence, p: &JavaType) -> Option<Fit> {
        let ty = v.value.get_type();
        let field = v.field.is_some();
        if ty == JavaType::Null {
            return None;
        }
        if p.is_reference() {
            if !ty.is_reference() {
                return None;
            }
            if ty == *p {
                return Some(if field {
                    Fit::ExactField
                } else {
                    Fit::ExactLocal
                });
            }
            if self.types.is_subtype(&ty, p)
                || matches!((&ty,p),(JavaType::Object(t),JavaType::Object(u)) if self.jdk.is_assignable_to(t,u))
            {
                let wide = matches!(p, JavaType::Object(s) if s == "java/lang/Object");
                return Some(match (field, wide) {
                    (true, false) => Fit::AssignableField,
                    (true, true) => Fit::AnyField,
                    (false, false) => Fit::AssignableLocal,
                    (false, true) => Fit::AnyLocal,
                });
            }
            if field
                && (matches!(&ty, JavaType::Object(t) if t == "java/lang/Object")
                    || matches!((&ty,p),(JavaType::Object(t),JavaType::Object(u)) if self.jdk.is_assignable_to(u,t)))
            {
                return Some(Fit::NarrowedField);
            }
            return None;
        }
        if !field {
            return None;
        }
        if p.is_int_like() && ty.is_int_like() {
            if *p == JavaType::Boolean
                && !matches!(v.value, JirExpr::ConstInt(0 | 1))
                && ty != JavaType::Boolean
            {
                return None;
            }
            return Some(if matches!(v.value, JirExpr::ConstInt(0)) {
                Fit::Zero
            } else {
                Fit::Scalar
            });
        }
        (ty == *p).then_some(Fit::Scalar)
    }
}
