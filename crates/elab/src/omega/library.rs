//! The library names and lemmas the emitted proofs apply, loaded once per run, and the ranges that bound a literal's reading.

use super::*;

/// A fact given by term (`arithmetic [e]`), elaborated in the context of the
/// `arithmetic`.
#[derive(Clone)]
pub(super) struct Extra {
    pub(super) term: Term,
    pub(super) ty: Value,
    pub(super) name: String,
    /// The fact as the program wrote it, when [`written`] can say.
    pub(super) written: Option<String>,
}

/// The definitions and constructors the proof is made of.
pub(super) struct Lib {
    /// Whether the proof fields of the records in scope are read as facts
    /// (`linear.rs`, `read_records`). Off at first: `arithmetic` as written
    /// turns it on only once the goal has failed without them
    /// ([`super::prove_reading_records`]), so a proof that didn't need them
    /// is the same term at the same cost; `cases` and `auto`, which try
    /// `arithmetic` on goals they expect to fail, leave it off.
    pub(super) record_fields: std::cell::Cell<bool>,
    /// Whether searches take chains of case splits as free
    /// ([`search::Limits::chains`]): the second try of `arithmetic` as
    /// written, after one whose search ran out of depth.
    pub(super) chains: std::cell::Cell<bool>,
    /// Whether a failed try for another tactic may be followed by one with
    /// chains free ([`super::chains_further`]).
    pub(super) chains_further: bool,
    /// Set when a search runs out of depth for its case splits.
    pub(super) too_deep: std::cell::Cell<bool>,
    /// Set when a number over [`MUL_LEFT_LIMIT`] times something was read.
    pub(super) large_met: std::cell::Cell<bool>,
    /// Set when a number too large to read made a term an error.
    pub(super) too_large: std::cell::Cell<bool>,
    /// The levels of the hypotheses not read, as facts given by term say the
    /// same ([`turning_multiples`]).
    pub(super) turned: std::cell::RefCell<Vec<usize>>,
    /// Set when a search gives up at one of its limits, so a larger one might
    /// find a proof.
    pub(super) cut_short: std::cell::Cell<bool>,
    /// The goal, when it is `auto` that asks. One that a catch-all arm's marks
    /// prove by themselves is left unproved, for `auto`'s own step to give
    /// its much shorter proof (`literal_facts.rs`).
    pub(super) auto_goal: Option<Value>,
    /// Whether what the arms above a catch-all say may be used
    /// (`linear::arm_facts`).
    pub(super) arms: bool,
    /// Whether what only a second try reads is read: types that hold one
    /// number, what a range refutes ([`Reader::read_range_further`]) and
    /// what is refuted of two comparisons ([`Reader::read_not_both`]).
    /// `cases` leaves it as it starts, not read.
    pub(super) further: std::cell::Cell<Further>,
    /// Set when what wasn't read, for [`Lib::further`], is about a range.
    pub(super) range_unread: std::cell::Cell<bool>,
    /// Set when what wasn't read is a fact that computes to one equation for
    /// each number of a long range ([`Ranges::computed_parts`]). Without its
    /// bounds the numbers are gone through, so it is read as soon as a proof
    /// without fails ([`reading_further`]).
    pub(super) long_range_unread: std::cell::Cell<bool>,
    /// Whether a side of a goal `p ∨ q` is taken apart. `auto`, `cases` and
    /// `byFacts` leave it as it starts, not.
    pub(super) either: std::cell::Cell<Either>,
    /// The splits left for taking sides apart ([`prove_apart`]).
    pub(super) goal_splits: std::cell::Cell<usize>,
    /// Whether what is being proved is one side of the goal alone, for a
    /// failure's message.
    pub(super) alone: std::cell::Cell<Alone>,
    /// What is known of a product of two unknowns ([`knowing_products`]).
    pub(super) products: std::cell::Cell<Products>,
    /// Which such products the searches that failed had.
    pub(super) met: std::cell::Cell<Met>,
    pub(super) ordering: DataId,
    pub(super) ordering_dec_eq: DefId,
    pub(super) less: (DataId, usize),
    pub(super) greater: (DataId, usize),
    pub(super) nat_comparisons: Comparisons,
    pub(super) int_comparisons: Comparisons,
    pub(super) prove: DefId,
    pub(super) prove_eq: DefId,
    pub(super) prove_int_eq: DefId,
    pub(super) check: DefId,
    pub(super) fact_holds: DefId,
    pub(super) leq_false: DefId,
    pub(super) leq_false_of_less: DefId,
    pub(super) and_left: DefId,
    pub(super) and_right: DefId,
    pub(super) and_intro: DefId,
    pub(super) false_of_not_true: DefId,
    pub(super) inspect: DefId,
    pub(super) or_elim: DefId,
    pub(super) or_left: DefId,
    pub(super) or_right: DefId,
    pub(super) or_false_left: DefId,
    pub(super) or_false_right: DefId,
    pub(super) or_false_intro: DefId,
    pub(super) and_false_elim: DefId,
    pub(super) and_false_left: DefId,
    pub(super) and_false_right: DefId,
    pub(super) not_true: DefId,
    pub(super) not_false: DefId,
    pub(super) not_of_false: DefId,
    pub(super) not_of_true: DefId,
    pub(super) prop_or_elim: DefId,
    pub(super) decidable: DataId,
    pub(super) refute: DefId,
    pub(super) decidable_not: DefId,
    pub(super) decidable_and: DefId,
    pub(super) decidable_or: DefId,
    /// `Decidable.elimProof d (ifYes: p → a) (ifNo: ¬p → a): a`.
    pub(super) elim_proof: DefId,
    pub(super) not_not_of: DefId,
    /// `Nat.decEq`, `Int.decEq` and `Bool.decEq`: the decisions of the
    /// equations a double negation is read through.
    pub(super) dec_eq: [DefId; 3],
    /// `Decidable.ifAndTest`, `ifAndBranch` and `ifAndIntro`.
    if_and: [DefId; 3],
    /// `Decidable.ifNotAndTest`, `ifNotAndBranch` and `ifNotAndIntro`.
    if_not_and: [DefId; 3],
    /// `Decidable.ifOrFalseTest` and `ifOrFalseBranch`, for
    /// [`BoolForm::IfOr`](super::prove::BoolForm::IfOr).
    pub(super) if_or_false: [DefId; 2],
    pub(super) holds_false: DefId,
    pub(super) and_fst: DefId,
    pub(super) and_snd: DefId,
    pub(super) mk_env: (DataId, usize),
    pub(super) nv: (DataId, usize),
    pub(super) nlit: (DataId, usize),
    pub(super) nadd: (DataId, usize),
    pub(super) nsucc: (DataId, usize),
    pub(super) mul_left: (DataId, usize),
    pub(super) mul_right: (DataId, usize),
    pub(super) iv: (DataId, usize),
    pub(super) iof_nat: (DataId, usize),
    pub(super) ineg_succ: (DataId, usize),
    pub(super) iadd: (DataId, usize),
    pub(super) ineg: (DataId, usize),
    pub(super) imul_left: (DataId, usize),
    pub(super) imul_right: (DataId, usize),
    pub(super) isub_nat: (DataId, usize),
    pub(super) fle: (DataId, usize),
    pub(super) feq: (DataId, usize),
    pub(super) fnotle: (DataId, usize),
    pub(super) fsub: (DataId, usize),
    pub(super) fmax: (DataId, usize),
    pub(super) fmin: (DataId, usize),
    pub(super) fne: (DataId, usize),
    pub(super) file: (DataId, usize),
    pub(super) finotle: (DataId, usize),
    pub(super) filt: (DataId, usize),
    pub(super) finotlt: (DataId, usize),
    pub(super) fieq: (DataId, usize),
    pub(super) fine: (DataId, usize),
    pub(super) gle: (DataId, usize),
    pub(super) gvoid: (DataId, usize),
    pub(super) gile: (DataId, usize),
    pub(super) gilt: (DataId, usize),
    pub(super) ginotle: (DataId, usize),
    pub(super) ginotlt: (DataId, usize),
    pub(super) mk_row: (DataId, usize),
    pub(super) input: (DataId, usize),
    pub(super) neg_goal: (DataId, usize),
    pub(super) nat_nonneg: (DataId, usize),
    pub(super) combine: (DataId, usize),
    pub(super) divide: (DataId, usize),
    pub(super) close: (DataId, usize),
    pub(super) then: (DataId, usize),
    pub(super) split: (DataId, usize),
    pub(super) cases: (DataId, usize),
    pub(super) max: DefId,
    pub(super) min: DefId,
    pub(super) mul_comm: DefId,
    pub(super) mul_assoc: DefId,
    pub(super) div_fuel_le: DefId,
    pub(super) div_fuel_bound: DefId,
    pub(super) div_fuel_zero: DefId,
    pub(super) int_mul_comm: DefId,
    pub(super) int_mul_assoc: DefId,
    pub(super) int_div_add_mod: DefId,
    pub(super) int_mod_nonneg: DefId,
    pub(super) int_mod_lt_abs: DefId,
    pub(super) int_ne_zero: DefId,
    pub(super) nat_abs_dichotomy: DefId,
    pub(super) to_nat_cases: DefId,
    pub(super) mod_cases: DefId,
    pub(super) succ_not_zero: DefId,
    pub(super) le_refl: DefId,
    pub(super) le_add_left: DefId,
    // The core's.
    pub(super) leq: DefId,
    pub(super) sub: DefId,
    pub(super) nat_equal: DefId,
    pub(super) equal_sound: DefId,
    pub(super) equal_false: DefId,
    pub(super) exfalso: DefId,
    pub(super) absurd: DefId,
    pub(super) add: DefId,
    pub(super) mul: DefId,
    pub(super) div: DefId,
    pub(super) div_fuel: DefId,
    pub(super) div_step: DefId,
    pub(super) ite: DefId,
    /// What `Decidable.elim` computes to (`crate::carry::elim_helper`).
    pub(super) elim_helper: Option<DefId>,
    pub(super) to_bool: DefId,
    pub(super) nat_dec_eq: DefId,
    pub(super) int_dec_eq: DefId,
    pub(super) not: DefId,
    pub(super) cong: DefId,
    pub(super) bool_not: DefId,
    pub(super) less_than: DefId,
    pub(super) int_add: DefId,
    pub(super) int_neg: DefId,
    pub(super) int_mul: DefId,
    pub(super) int_div: DefId,
    pub(super) int_mod: DefId,
    pub(super) nat_abs: DefId,
    pub(super) to_nat: DefId,
    pub(super) int_leq: DefId,
    pub(super) int_less: DefId,
    pub(super) sub_nat_nat: DefId,
    pub(super) sub_nat_nat_from: DefId,
    pub(super) nat: DataId,
    pub(super) int: DataId,
    pub(super) bool: DataId,
    pub(super) void: DataId,
    pub(super) and: DataId,
    pub(super) or: DataId,
    pub(super) unit: DataId,
    pub(super) tru: (DataId, usize),
    pub(super) fls: (DataId, usize),
    pub(super) nil: (DataId, usize),
    pub(super) cons: (DataId, usize),
    pub(super) mk_pair: (DataId, usize),
    pub(super) of_nat: (DataId, usize),
    pub(super) neg_succ: (DataId, usize),
    pub(super) succ: (DataId, usize),
    /// How far the search may go.
    pub(super) limits: search::Limits,
    /// The range lemmas, when the list library is loaded.
    pub(super) ranges: Option<Ranges>,
    /// `Fin.toNat` and the lemmas bounding and unfolding it, when `Fin` is loaded.
    pub(super) fins: Option<Fins>,
}

/// `Fin.toNat`, `Fin.ofNatLt` and the lemmas reading a `Fin.toNat` atom: `i`
/// is below `n` (`Fin.toNatLt`) and `(Fin.ofNatLt n i h).toNat` is `i`
/// (`Fin.toNatOfNatLt`).
pub(super) struct Fins {
    pub(super) to_nat: DefId,
    pub(super) of_nat_lt: DefId,
    pub(super) to_nat_lt: DefId,
    pub(super) to_nat_of_nat_lt: DefId,
}

impl Fins {
    pub(super) fn new(cx: &Ctx) -> Option<Fins> {
        let def = |key: &str| match cx.e.named(key) {
            Some((Global::Def(id), _)) => Some(*id),
            _ => None,
        };
        Some(Fins {
            to_nat: def("Std.Fin.toNat")?,
            of_nat_lt: def("Std.Fin.ofNatLt")?,
            to_nat_lt: def("Std.Fin.toNatLt")?,
            to_nat_of_nat_lt: def("Std.Fin.toNatOfNatLt")?,
        })
    }
}

/// What reads `x ∈ a ..< b` as `a ≤ x < b` and back.
pub(super) struct Ranges {
    pub(super) mem: DefId,
    /// What `Mem` unfolds to, `Any (y => y = x) xs`, which is how a goal arrives.
    pub(super) any: DefId,
    pub(super) range: DefId,
    pub(super) range_from: DefId,
    /// `List.memRangeBounds x a b (m: x ∈ a ..< b): a ≤ x < b`.
    pub(super) bounds: DefId,
    /// `List.memRangeOf x a b (h: a ≤ x < b): x ∈ a ..< b`.
    pub(super) of: DefId,
    /// `List.memRangeFrom x c s (m: x ∈ List.rangeFrom c s): s ≤ x < s + c`.
    pub(super) from_bounds: DefId,
    /// `List.memRangeFromOf x c s (h: s ≤ x < s + c): x ∈ List.rangeFrom c s`.
    pub(super) from_of: DefId,
    /// `List.notMemRange x a b (h: x ∉ a ..< b): x < a ∨ b ≤ x`.
    pub(super) outside: DefId,
    /// `List.notMemRangeFrom x c s (h: x ∉ List.rangeFrom c s): x < s ∨ s + c ≤ x`.
    pub(super) from_outside: DefId,
    /// The `Int` range's, when its file is loaded.
    pub(super) int: Option<IntRanges>,
    /// The stepped range's bounds lemma, when `List/Stride.sw` is loaded.
    pub(super) step: Option<StepRanges>,
}

/// `List.stepRange`, and the lemma reading `x ∈ List.stepRange a b p` as `a ≤ x < b`.
/// Only that direction: the bounds don't give membership, the step's own
/// condition is also needed.
pub(super) struct StepRanges {
    pub(super) range: DefId,
    /// `List.memStepRangeBounds x a b p (m: x ∈ List.stepRange a b p): a ≤ x < b`.
    pub(super) bounds: DefId,
}

/// `Int.range`, and the lemmas reading `x ∈ Int.range a b` as its bounds.
pub(super) struct IntRanges {
    pub(super) range: DefId,
    /// `Int.memRangeBounds x a b (m: x ∈ Int.range a b): a ≤ x < b`.
    pub(super) bounds: DefId,
    /// `Int.memRangeOf x a b (h: a ≤ x < b): x ∈ Int.range a b`.
    pub(super) of: DefId,
    pub(super) range_from: DefId,
    /// `Int.memRangeFrom x c s (m: x ∈ Int.rangeFrom c s): s ≤ x < s + c.toInt`.
    pub(super) from_bounds: DefId,
    /// `Int.memRangeFromOf x c s (h: s ≤ x < s + c.toInt): x ∈ Int.rangeFrom c s`.
    pub(super) from_of: DefId,
    /// `Int.notMemRange x a b (h: x ∉ Int.range a b): x < a ∨ b ≤ x`.
    pub(super) outside: DefId,
    /// `Int.notMemRangeFrom x c s (h: x ∉ Int.rangeFrom c s): x < s ∨ s + c.toInt ≤ x`.
    pub(super) from_outside: DefId,
}

impl Ranges {
    pub(super) fn new(cx: &Ctx) -> Option<Ranges> {
        let def = |key: &str| match cx.e.named(key) {
            Some((Global::Def(id), _)) => Some(*id),
            _ => None,
        };
        Some(Ranges {
            mem: def("Std.List.Mem")?,
            any: def("Std.List.Any")?,
            range: def("Std.List.range")?,
            range_from: def("Std.List.rangeFrom")?,
            bounds: def("Std.List.memRangeBounds")?,
            of: def("Std.List.memRangeOf")?,
            from_bounds: def("Std.List.memRangeFrom")?,
            from_of: def("Std.List.memRangeFromOf")?,
            outside: def("Std.List.notMemRange")?,
            from_outside: def("Std.List.notMemRangeFrom")?,
            int: (|| {
                Some(IntRanges {
                    range: def("Std.Int.range")?,
                    bounds: def("Std.Int.memRangeBounds")?,
                    of: def("Std.Int.memRangeOf")?,
                    range_from: def("Std.Int.rangeFrom")?,
                    from_bounds: def("Std.Int.memRangeFrom")?,
                    from_of: def("Std.Int.memRangeFromOf")?,
                    outside: def("Std.Int.notMemRange")?,
                    from_outside: def("Std.Int.notMemRangeFrom")?,
                })
            })(),
            step: (|| {
                Some(StepRanges {
                    range: def("Std.List.stepRange")?,
                    bounds: def("Std.List.memStepRangeBounds")?,
                })
            })(),
        })
    }

    /// For a membership `x ∈ xs` in a range (`List.range a b`, or what it
    /// unfolds to, `List.rangeFrom c s`), the lemma that takes it apart
    /// or builds it, and its three arguments: `x` and the range's.
    pub(super) fn parts(&self, cx: &Ctx, prop: &Value) -> Result<Option<RangeParts>> {
        match self.membership(cx, prop)? {
            Some((x, xs)) => self.range_parts(cx, &x, &xs),
            None => Ok(None),
        }
    }

    /// [`Ranges::parts`] where `xs` is a name for a range with numbers for
    /// ends, `def digits: List Int := 0 ..< 10`: it computes to a list written
    /// out, so the range is seen only a step at a time.
    pub(super) fn named_parts(&self, cx: &Ctx, prop: &Value) -> Result<Option<RangeParts>> {
        let Some((x, mut xs)) = self.membership(cx, prop)? else {
            return Ok(None);
        };
        for _ in 0..RANGE_NAMES {
            let Value::Call(id, spine, _) = &xs else {
                return Ok(None);
            };
            if stitchwort_core::value::is_call_field(spine) {
                return Ok(None);
            }
            xs = stitchwort_core::value::unfold_once(&cx.g(), *id, spine.clone())?;
            if let Some(parts) = self.range_parts(cx, &x, &xs)? {
                return Ok(Some(parts));
            }
        }
        Ok(None)
    }

    /// `prop` as a membership in a range whose ends are known, if it is one
    /// computed, `3 = x ∨ 4 = x ∨ … ∨ Void`: the kernel has the two as the
    /// same proposition. Only where it is of more than [`WRITTEN_OUT`]
    /// numbers, unless `short`.
    pub(super) fn computed_parts(
        &self,
        cx: &Ctx,
        lib: &Lib,
        prop: &Value,
        short: bool,
    ) -> Result<Option<RangeParts>> {
        let g = cx.g();
        let mut found: Option<(bool, i128)> = None;
        let mut elements: Vec<Value> = Vec::new();
        let mut rest = force(&g, prop.clone())?;
        loop {
            let Value::Data(d, params) = &rest else {
                return Ok(None);
            };
            if *d == lib.void {
                break;
            }
            let [side, others] = &params[..] else {
                return Ok(None);
            };
            if *d != lib.or {
                return Ok(None);
            }
            let Value::Eq(_, number, x) = force(&g, side.clone())? else {
                return Ok(None);
            };
            let Some((int, number)) = whole_number(cx, lib, &number)? else {
                return Ok(None);
            };
            match found {
                None if int && self.int.is_none() => return Ok(None),
                None => found = Some((int, number)),
                Some((_, first)) if first.checked_add(elements.len() as i128) == Some(number) => {}
                Some(_) => return Ok(None),
            }
            elements.push((*x).clone());
            rest = force(&g, others.clone())?;
        }
        let Some((int, first)) = found else {
            return Ok(None);
        };
        if elements.len() <= WRITTEN_OUT && !short {
            return Ok(None);
        }
        let x = &elements[0];
        for other in &elements[1..] {
            if !conv(&g, cx.level(), x, other)? {
                return Ok(None);
            }
        }
        let Some(end) = first.checked_add(elements.len() as i128) else {
            return Ok(None);
        };
        let kind = match (int, &self.int) {
            (false, _) => RangeKind::Range,
            (true, Some(_)) => RangeKind::Int,
            (true, None) => return Ok(None),
        };
        let mut args = vec![both(cx, x)?];
        for end in [first, end] {
            let term = match int {
                true => lib.int(end),
                false => nat_term(end.unsigned_abs()),
            };
            let value = cx.eval(&term)?;
            args.push((term, value));
        }
        Ok(Some((kind, args)))
    }

    /// `x` and `xs` where `prop` is `x ∈ xs` in a list.
    fn membership(&self, cx: &Ctx, prop: &Value) -> Result<Option<(Value, Value)>> {
        let args = match prop {
            Value::Call(id, spine, _)
                if *id == self.mem && !stitchwort_core::value::is_call_field(spine) =>
            {
                stitchwort_core::value::call_args(spine)
            }
            Value::Neutral(Head::Def(id), spine)
                if *id == self.mem && !stitchwort_core::value::is_call_field(spine) =>
            {
                spine
                    .iter()
                    .filter_map(|e| match e {
                        Elim::App(v, icit) => Some((v.clone(), *icit)),
                        Elim::J { .. } | Elim::Proj(..) => None,
                    })
                    .collect()
            }
            // `Mem x xs` unfolded: `Any (y => y = x) xs`.
            Value::Neutral(Head::Def(id), spine) if *id == self.any => {
                let [Elim::App(elem, _), Elim::App(pred, _), Elim::App(xs, _)] =
                    spine.iter().as_slice()
                else {
                    return Ok(None);
                };
                let probe = Value::var_unmarked(cx.level());
                let Value::Eq(_, l, x) = force(&cx.g(), apply(&cx.g(), pred.clone(), probe)?)?
                else {
                    return Ok(None);
                };
                // Only `y => y = x`, with `x` not depending on `y`: any
                // other predicate is not a membership.
                let is_probe = matches!(
                    force(&cx.g(), (*l).clone())?,
                    Value::Neutral(Head::Var(level, _, _), spine)
                        if level == cx.level() && spine.is_empty()
                );
                if !is_probe || crate::check::quote_folded(&cx.g(), cx.level() + 1, &x)?.mentions(0)
                {
                    return Ok(None);
                }
                vec![
                    (elem.clone(), Icit::Implicit),
                    ((*x).clone(), Icit::Explicit),
                    (xs.clone(), Icit::Explicit),
                ]
            }
            _ => return Ok(None),
        };
        Ok(match args.as_slice() {
            [_, (x, _), (xs, _)] => Some((x.clone(), xs.clone())),
            _ => None,
        })
    }

    /// [`Ranges::parts`] of `x ∈ xs`.
    fn range_parts(&self, cx: &Ctx, x: &Value, xs: &Value) -> Result<Option<RangeParts>> {
        let found = match xs {
            Value::Call(id, spine, _)
                if *id == self.range && !stitchwort_core::value::is_call_field(spine) =>
            {
                let ends = stitchwort_core::value::call_args(spine);
                let [(a, _), (b, _)] = ends.as_slice() else {
                    return Ok(None);
                };
                (RangeKind::Range, [x.clone(), a.clone(), b.clone()])
            }
            Value::Call(id, spine, _)
                if self.int.as_ref().is_some_and(|int| *id == int.range)
                    && !stitchwort_core::value::is_call_field(spine) =>
            {
                let ends = stitchwort_core::value::call_args(spine);
                let [(a, _), (b, _)] = ends.as_slice() else {
                    return Ok(None);
                };
                (RangeKind::Int, [x.clone(), a.clone(), b.clone()])
            }
            Value::Call(id, spine, _)
                if self.step.as_ref().is_some_and(|step| *id == step.range)
                    && !stitchwort_core::value::is_call_field(spine) =>
            {
                let ends = stitchwort_core::value::call_args(spine);
                let [(a, _), (b, _), (p, _)] = ends.as_slice() else {
                    return Ok(None);
                };
                return Ok(Some((
                    RangeKind::Step,
                    vec![both(cx, x)?, both(cx, a)?, both(cx, b)?, both(cx, p)?],
                )));
            }
            _ => match force(&cx.g(), xs.clone())? {
                Value::Neutral(Head::Def(id), spine) if id == self.range_from => {
                    let [Elim::App(c, _), Elim::App(s, _)] = spine.iter().as_slice() else {
                        return Ok(None);
                    };
                    return Ok(Some((
                        RangeKind::From,
                        vec![both(cx, x)?, both(cx, c)?, both(cx, s)?],
                    )));
                }
                Value::Neutral(Head::Def(id), spine)
                    if self.int.as_ref().is_some_and(|int| id == int.range_from) =>
                {
                    let [Elim::App(c, _), Elim::App(s, _)] = spine.iter().as_slice() else {
                        return Ok(None);
                    };
                    return Ok(Some((
                        RangeKind::IntFrom,
                        vec![both(cx, x)?, both(cx, c)?, both(cx, s)?],
                    )));
                }
                _ => return Ok(None),
            },
        };
        let (kind, [x, a, b]) = found;
        Ok(Some((
            kind,
            vec![both(cx, &x)?, both(cx, &a)?, both(cx, &b)?],
        )))
    }
}

/// The most numbers of a range that a membership in it may be computed to and
/// is still read as the disjunction that says it is one of them.
pub(super) const WRITTEN_OUT: usize = 64;

/// `value`, forced, if it is a number written out, and whether it is an
/// `Int`.
pub(super) fn whole_number(cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<(bool, i128)>> {
    let nat = |value: &Value| -> Result<Option<i128>> {
        Ok(match force(&cx.g(), value.clone())? {
            Value::Nat(n) => i128::try_from(&*n).ok(),
            _ => None,
        })
    };
    let value = force(&cx.g(), value.clone())?;
    if let Value::Ctor(d, c, fields) = &value
        && let [n] = &fields[..]
        && ((*d, *c) == lib.of_nat || (*d, *c) == lib.neg_succ)
    {
        let n = nat(n)?;
        return Ok(match (*d, *c) == lib.of_nat {
            true => n,
            false => n.and_then(|n| n.checked_add(1)).map(|n| -n),
        }
        .map(|n| (true, n)));
    }
    Ok(nat(&value)?.map(|n| (false, n)))
}

/// How many names, one for the next, [`Ranges::named_parts`] looks behind.
const RANGE_NAMES: usize = 4;

/// A range membership's kind and the lemma's first three arguments.
pub(super) type RangeParts = (RangeKind, Vec<(Term, Value)>);

#[derive(Clone, Copy)]
pub(super) enum RangeKind {
    /// `List.range a b`.
    Range,
    /// `List.rangeFrom c s`, what a range unfolds to.
    From,
    /// `Int.range a b`.
    Int,
    /// `Int.rangeFrom c s`, what an `Int` range unfolds to.
    IntFrom,
    /// `List.stepRange a b p`: read as its bounds, never proved from them.
    Step,
}

impl Ranges {
    /// The lemma reading a membership of `kind` as its bounds.
    pub(super) fn bounds(&self, kind: RangeKind) -> DefId {
        match (kind, &self.int) {
            (RangeKind::Range, _) => self.bounds,
            (RangeKind::Step, _) => {
                self.step
                    .as_ref()
                    .expect("a stepped range is found only when its lemma is loaded")
                    .bounds
            }
            (RangeKind::From, _) => self.from_bounds,
            (RangeKind::Int, Some(int)) => int.bounds,
            (RangeKind::IntFrom, Some(int)) => int.from_bounds,
            (RangeKind::Int | RangeKind::IntFrom, None) => {
                unreachable!("an `Int` range is found only when its lemmas are loaded")
            }
        }
    }

    /// The lemma reading `x ∉ xs`, for a range of `kind`, as `x` being before it or
    /// past it.
    pub(super) fn outside(&self, kind: RangeKind) -> DefId {
        match (kind, &self.int) {
            (RangeKind::Range, _) => self.outside,
            (RangeKind::From, _) => self.from_outside,
            (RangeKind::Int, Some(int)) => int.outside,
            (RangeKind::IntFrom, Some(int)) => int.from_outside,
            (RangeKind::Int | RangeKind::IntFrom, None) => {
                unreachable!("an `Int` range is found only when its lemmas are loaded")
            }
            (RangeKind::Step, _) => unreachable!("a number between a stepped range's is outside"),
        }
    }

    /// The lemma proving a membership of `kind` from its bounds.
    pub(super) fn of(&self, kind: RangeKind) -> DefId {
        match (kind, &self.int) {
            (RangeKind::Range, _) => self.of,
            (RangeKind::Step, _) => {
                unreachable!("a stepped range's membership isn't proved from bounds")
            }
            (RangeKind::From, _) => self.from_of,
            (RangeKind::Int, Some(int)) => int.of,
            (RangeKind::IntFrom, Some(int)) => int.from_of,
            (RangeKind::Int | RangeKind::IntFrom, None) => {
                unreachable!("an `Int` range is found only when its lemmas are loaded")
            }
        }
    }
}

impl Lib {
    pub(super) fn new(cx: &Ctx, span: Span) -> Result<Lib> {
        let missing = |key: &str| {
            crate::library_needs::before_the_library(cx, "arithmetic", span)
                .unwrap_or_else(|| internal(span, crate::library_needs::unavailable(cx, key)))
        };
        let def = |key: &str| match cx.e.named(key) {
            Some((Global::Def(id), _)) => Ok(*id),
            _ => Err(missing(key)),
        };
        let ctor = |key: &str| match cx.e.named(key) {
            Some((Global::Ctor(d, i), _)) => Ok((*d, *i)),
            _ => Err(missing(key)),
        };
        Ok(Lib {
            record_fields: std::cell::Cell::new(false),
            chains: std::cell::Cell::new(false),
            chains_further: false,
            too_deep: std::cell::Cell::new(false),
            cut_short: std::cell::Cell::new(false),
            large_met: std::cell::Cell::new(false),
            too_large: std::cell::Cell::new(false),
            turned: std::cell::RefCell::default(),
            auto_goal: None,
            arms: true,
            further: std::cell::Cell::new(Further::Unmet),
            range_unread: std::cell::Cell::new(false),
            long_range_unread: std::cell::Cell::new(false),
            either: std::cell::Cell::new(Either::Unmet),
            goal_splits: std::cell::Cell::new(0),
            alone: std::cell::Cell::new(Alone::No),
            products: std::cell::Cell::new(Products::Atoms),
            met: std::cell::Cell::default(),
            ordering: builtin_data(cx, Builtin::Ordering)?,
            ordering_dec_eq: def("Std.Ordering.decEq")?,
            less: builtin_ctor(cx, Builtin::OrderingLess)?,
            greater: builtin_ctor(cx, Builtin::OrderingGreater)?,
            nat_comparisons: Comparisons {
                less: [def("Std.Nat.lessOfCompare")?, def("Std.Nat.compareOfLess")?],
                le: [def("Std.Nat.leOfCompare")?, def("Std.Nat.compareOfLe")?],
                more: [def("Std.Nat.moreOfCompare")?, def("Std.Nat.compareOfMore")?],
            },
            int_comparisons: Comparisons {
                less: [def("Std.Int.lessOfCompare")?, def("Std.Int.compareOfLess")?],
                le: [def("Std.Int.leOfCompare")?, def("Std.Int.compareOfLe")?],
                more: [def("Std.Int.moreOfCompare")?, def("Std.Int.compareOfMore")?],
            },
            prove: def("Std.Omega.prove")?,
            prove_eq: def("Std.Omega.proveEq")?,
            prove_int_eq: def("Std.Omega.proveIntEq")?,
            check: def("Std.Omega.check")?,
            fact_holds: def("Std.Omega.Fact.holds")?,
            leq_false: def("Std.Nat.leqFalse")?,
            leq_false_of_less: def("Std.Nat.leqFalseOfLess")?,
            and_left: def("Std.Bool.andLeft")?,
            and_right: def("Std.Bool.andRight")?,
            and_intro: def("Std.Bool.andIntro")?,
            false_of_not_true: def("Std.Bool.falseOfNotTrue")?,
            inspect: def("Std.Bool.inspect")?,
            or_elim: def("Std.Bool.orElim")?,
            or_left: def("Std.Bool.orLeft")?,
            or_right: def("Std.Bool.orRight")?,
            or_false_left: def("Std.Bool.orFalseLeft")?,
            or_false_right: def("Std.Bool.orFalseRight")?,
            or_false_intro: def("Std.Bool.orFalseIntro")?,
            and_false_elim: def("Std.Bool.andFalseElim")?,
            and_false_left: def("Std.Bool.andFalseLeft")?,
            and_false_right: def("Std.Bool.andFalseRight")?,
            not_true: def("Std.Bool.notTrue")?,
            not_false: def("Std.Bool.notFalse")?,
            not_of_false: def("Std.Bool.notOfFalse")?,
            not_of_true: def("Std.Bool.notOfTrue")?,
            prop_or_elim: def("Std.Or.elim")?,
            decidable: cx
                .g()
                .env
                .registry()
                .data(Builtin::Decidable)
                .ok_or_else(|| missing("Decidable"))?,
            refute: cx
                .g()
                .env
                .registry()
                .def(Builtin::Refute)
                .ok_or_else(|| missing("Std.Decidable.refute"))?,
            decidable_not: def("Std.Decidable.not")?,
            decidable_and: def("Std.Decidable.and")?,
            decidable_or: def("Std.Decidable.or")?,
            elim_proof: def("Std.Decidable.elimProof")?,
            not_not_of: def("Std.Decidable.notNotOf")?,
            dec_eq: [
                def("Std.Nat.decEq")?,
                def("Std.Int.decEq")?,
                def("Std.Bool.decEq")?,
            ],
            if_and: [
                def("Std.Decidable.ifAndTest")?,
                def("Std.Decidable.ifAndBranch")?,
                def("Std.Decidable.ifAndIntro")?,
            ],
            if_not_and: [
                def("Std.Decidable.ifNotAndTest")?,
                def("Std.Decidable.ifNotAndBranch")?,
                def("Std.Decidable.ifNotAndIntro")?,
            ],
            if_or_false: [
                def("Std.Decidable.ifOrFalseTest")?,
                def("Std.Decidable.ifOrFalseBranch")?,
            ],
            holds_false: cx
                .g()
                .env
                .registry()
                .def(Builtin::HoldsFalse)
                .ok_or_else(|| missing("Std.Decidable.holdsFalse"))?,
            and_fst: def("Std.And.left")?,
            and_snd: def("Std.And.right")?,
            mk_env: ctor("Std.Omega.Env.MkEnv")?,
            nv: ctor("Std.Omega.NTerm.NV")?,
            nlit: ctor("Std.Omega.NTerm.NLit")?,
            nadd: ctor("Std.Omega.NTerm.NAdd")?,
            nsucc: ctor("Std.Omega.NTerm.NSucc")?,
            mul_left: ctor("Std.Omega.NTerm.MulLeft")?,
            mul_right: ctor("Std.Omega.NTerm.MulRight")?,
            iv: ctor("Std.Omega.ITerm.IV")?,
            iof_nat: ctor("Std.Omega.ITerm.IOfNat")?,
            ineg_succ: ctor("Std.Omega.ITerm.INegSucc")?,
            iadd: ctor("Std.Omega.ITerm.IAdd")?,
            ineg: ctor("Std.Omega.ITerm.INeg")?,
            imul_left: ctor("Std.Omega.ITerm.IMulLeft")?,
            imul_right: ctor("Std.Omega.ITerm.IMulRight")?,
            isub_nat: ctor("Std.Omega.ITerm.ISubNat")?,
            fle: ctor("Std.Omega.Fact.FLe")?,
            feq: ctor("Std.Omega.Fact.FEq")?,
            fnotle: ctor("Std.Omega.Fact.FNotLe")?,
            fsub: ctor("Std.Omega.Fact.FSub")?,
            fmax: ctor("Std.Omega.Fact.FMax")?,
            fmin: ctor("Std.Omega.Fact.FMin")?,
            fne: ctor("Std.Omega.Fact.FNe")?,
            file: ctor("Std.Omega.Fact.FILe")?,
            finotle: ctor("Std.Omega.Fact.FINotLe")?,
            filt: ctor("Std.Omega.Fact.FILt")?,
            finotlt: ctor("Std.Omega.Fact.FINotLt")?,
            fieq: ctor("Std.Omega.Fact.FIEq")?,
            fine: ctor("Std.Omega.Fact.FINe")?,
            gle: ctor("Std.Omega.Goal.GLe")?,
            gvoid: ctor("Std.Omega.Goal.GVoid")?,
            gile: ctor("Std.Omega.Goal.GILe")?,
            gilt: ctor("Std.Omega.Goal.GILt")?,
            ginotle: ctor("Std.Omega.Goal.GINotLe")?,
            ginotlt: ctor("Std.Omega.Goal.GINotLt")?,
            mk_row: ctor("Std.Omega.Row.MkRow")?,
            input: ctor("Std.Omega.Step.Input")?,
            neg_goal: ctor("Std.Omega.Step.NegGoal")?,
            nat_nonneg: ctor("Std.Omega.Step.NatNonneg")?,
            combine: ctor("Std.Omega.Step.Combine")?,
            divide: ctor("Std.Omega.Step.Divide")?,
            close: ctor("Std.Omega.Cert.Close")?,
            then: ctor("Std.Omega.Cert.Then")?,
            split: ctor("Std.Omega.Cert.Split")?,
            cases: ctor("Std.Omega.Cert.Cases")?,
            max: def("Std.Nat.max")?,
            min: def("Std.Nat.min")?,
            mul_comm: def("Std.Nat.mulComm")?,
            mul_assoc: def("Std.Nat.mulAssoc")?,
            div_fuel_le: def("Std.Nat.divFuelLe")?,
            div_fuel_bound: def("Std.Nat.divFuelBound")?,
            div_fuel_zero: def("Std.Nat.divFuelZero")?,
            int_mul_comm: def("Std.Int.mulComm")?,
            int_mul_assoc: def("Std.Int.mulAssoc")?,
            int_div_add_mod: def("Std.Int.divAddMod")?,
            int_mod_nonneg: def("Std.Int.modNonneg")?,
            int_mod_lt_abs: def("Std.Int.modLtAbs")?,
            int_ne_zero: def("Std.Int.neZeroOfNatAbs")?,
            nat_abs_dichotomy: def("Std.Int.natAbsDichotomy")?,
            to_nat_cases: def("Std.Int.toNatCases")?,
            mod_cases: def("Std.Nat.modCases")?,
            succ_not_zero: def("Std.Nat.succNotZero")?,
            le_refl: def("Std.Nat.leRefl")?,
            le_add_left: def("Std.Nat.leAddLeft")?,
            leq: builtin_def(cx, Builtin::Leq)?,
            sub: builtin_def(cx, Builtin::Sub)?,
            nat_equal: builtin_def(cx, Builtin::EqNat)?,
            equal_sound: builtin_def(cx, Builtin::EqNatSound)?,
            equal_false: builtin_def(cx, Builtin::NatNeq)?,
            exfalso: builtin_def(cx, Builtin::VoidImpossible)?,
            absurd: builtin_def(cx, Builtin::VoidAbsurd)?,
            add: builtin_def(cx, Builtin::Add)?,
            mul: builtin_def(cx, Builtin::Mul)?,
            div: builtin_def(cx, Builtin::Div)?,
            div_fuel: builtin_def(cx, Builtin::DivFuel)?,
            div_step: builtin_def(cx, Builtin::DivStep)?,
            ite: builtin_def(cx, Builtin::IfThenElse)?,
            elim_helper: crate::carry::elim_helper(&cx.g()),
            to_bool: builtin_def(cx, Builtin::Holds)?,
            nat_dec_eq: def("Std.Nat.decEq")?,
            int_dec_eq: builtin_def(cx, Builtin::DecEqInt)?,
            not: builtin_def(cx, Builtin::Not)?,
            cong: builtin_def(cx, Builtin::Cong)?,
            bool_not: builtin_def(cx, Builtin::BoolNot)?,
            less_than: builtin_def(cx, Builtin::LessThan)?,
            int_add: builtin_def(cx, Builtin::IntAdd)?,
            int_neg: builtin_def(cx, Builtin::IntNeg)?,
            int_mul: builtin_def(cx, Builtin::IntMul)?,
            int_div: builtin_def(cx, Builtin::IntDiv)?,
            int_mod: builtin_def(cx, Builtin::IntMod)?,
            nat_abs: builtin_def(cx, Builtin::IntNatAbs)?,
            to_nat: def("Std.Int.toNat")?,
            int_leq: builtin_def(cx, Builtin::IntLeq)?,
            int_less: builtin_def(cx, Builtin::IntLess)?,
            sub_nat_nat: def("Std.Int.subNatNat")?,
            sub_nat_nat_from: def("Std.Int.subNatNatFrom")?,
            nat: builtin_data(cx, Builtin::Nat)?,
            int: builtin_data(cx, Builtin::Int)?,
            bool: builtin_data(cx, Builtin::Bool)?,
            void: builtin_data(cx, Builtin::Void)?,
            and: builtin_data(cx, Builtin::And)?,
            or: builtin_data(cx, Builtin::Or)?,
            unit: builtin_data(cx, Builtin::Unit)?,
            tru: builtin_ctor(cx, Builtin::True)?,
            fls: builtin_ctor(cx, Builtin::False)?,
            nil: builtin_ctor(cx, Builtin::Nil)?,
            cons: builtin_ctor(cx, Builtin::Cons)?,
            mk_pair: builtin_ctor(cx, Builtin::MkPair)?,
            of_nat: builtin_ctor(cx, Builtin::OfNat)?,
            neg_succ: builtin_ctor(cx, Builtin::NegSucc)?,
            succ: builtin_ctor(cx, Builtin::Succ)?,
            limits: search::LIMITS,
            ranges: Ranges::new(cx),
            fins: Fins::new(cx),
        })
    }

    /// The test, branch and intro lemmas of [`BoolForm::IfAnd`]: for the
    /// then branch, or the else branch.
    pub(super) fn if_and_lemmas(&self, then: bool) -> [DefId; 3] {
        if then { self.if_and } else { self.if_not_and }
    }

    pub(super) fn ctor(&self, which: (DataId, usize), fields: Vec<Term>) -> Term {
        Term::ctor(which.0, which.1, fields)
    }

    pub(super) fn list(&self, items: Vec<Term>) -> Term {
        let mut list = self.ctor(self.nil, Vec::new());
        for item in items.into_iter().rev() {
            list = self.ctor(self.cons, vec![item, list]);
        }
        list
    }

    pub(super) fn int(&self, v: i128) -> Term {
        if v >= 0 {
            self.ctor(self.of_nat, vec![nat_term(v.unsigned_abs())])
        } else {
            self.ctor(self.neg_succ, vec![nat_term((-(v + 1)).unsigned_abs())])
        }
    }
}
