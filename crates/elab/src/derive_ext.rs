//! A generated extensionality lemma for each record that can have one
//! (SW-263, D503), like Lean's `@[ext]`:
//!
//! ```text
//! type Mod (n: Nat) = { value: Nat, isLt: value < Mod.size n }
//!
//! theorem Mod.ext [n: _] (x: Mod n) (y: Mod n) (valueEq: x.value = y.value): x = y
//! ```
//!
//! Two records are equal when their data fields are: there's a hypothesis
//! `x.f = y.f` for each data field `f`, and the proof fields are left out,
//! as any two proofs of the same proposition are equal: conversion treats two
//! proofs as equal (rule I, docs/core.md "Proof irrelevance"), so
//! `Refl`/`J` carrying a field's proof along needs no equation between
//! proofs. The proof is the one derived `==` uses (`derive::fields_equal`): each data field's
//! `J`, carrying the proofs along. It's source, elaborated and checked like
//! any theorem, so the kernel checks it.
//!
//! It's generated for a declared record (not an interface, not a
//! proposition, not defined together with other types, without indices)
//! whose fields are
//!
//! - data that doesn't depend on earlier fields (any type, functions too),
//!   or
//! - a proof of any proposition (D4187), depending on the parameters and
//!   earlier data fields only.
//!
//! A proof field whose type mentions an earlier proof field isn't handled
//! yet, a data field of computation type has no `x.f = y.f` (an
//! operand of `=` is run in place), a data field whose type mentions an
//! earlier field has no `x.f = y.f` to state, and nor has one whose type starts
//! with an implicit parameter (`∀ [a: Type] => f a → f a`): each `x.f` is given
//! an argument for it, which nothing says. Then nothing is generated, nor for the library's
//! own records (its index lists names from source; `Std.Mod` has its own).
//! A module that declares
//! its own `T.ext` keeps it, with no error: the generated one is skipped, as
//! for `DecEq` instances.
//!
//! The names are the field's own (`valueEq`), `x`, `y` and the parameters'.

use stitchwort_core::value::{eval, force};
use stitchwort_core::{DataId, Icit, Sort, Value};
use stitchwort_syntax::ast::{self, BinOp, Bracket, Decl, Expr, NodeId, Pattern};

use crate::{Elaborator, Result, derive::fields_equal, interfaces};

impl Elaborator {
    /// After record `d` is admitted, and its `DecEq` derived: `T.ext`, if
    /// it can be generated and the module doesn't declare one.
    pub(crate) fn derive_record_ext(&mut self, d: DataId) -> Result<()> {
        let data = self.kernel.data(d);
        // The lazy-loading index lists a library file's names from its source,
        // so a generated `T.ext` would be a name it doesn't promise.
        if self.unit.loading_prelude
            || data.sort() == Sort::Prop
            || !data.indices().is_empty()
            || data.ctors().len() != 1
        {
            return Ok(());
        }
        let Some(dec_eq) = interfaces::dec_eq(self) else {
            return Ok(());
        };
        if self.declares_ext() {
            return Ok(());
        }
        let plan = match self.field_plan_for(d, dec_eq, "an extensionality lemma", false, None)? {
            Ok(plan) => plan,
            Err(_) => return Ok(()),
        };
        for (k, kind) in plan.fields[0][0].iter().enumerate() {
            if *kind != crate::derive::Field::Proof && self.takes_implicit(d, 0, k)? {
                return Ok(());
            }
        }
        // `T.%mk%P%k`, the proof fields' types.
        for (k, kind) in plan.fields[0][0].iter().enumerate() {
            if *kind == crate::derive::Field::Proof {
                self.derive_proof_type(d, 0, k)?;
            }
        }
        self.clear_metas();
        let (signature, equation) = self.ext_source(d, &plan.fields[0][0]);
        let result = self.definition(&signature, std::slice::from_ref(&equation));
        self.clear_metas();
        match result {
            Err(e) if crate::undo::fatal(&e) => Err(e),
            // A limit (`E-INSTANCE-BUDGET`) comes back as `Ok`: no `T.ext`.
            Err(e) => self
                .generated_failure("`T.ext`", d, &(signature, equation), &e)
                .map(|_| ()),
            Ok(()) => Ok(()),
        }
    }

    /// Whether the type of field `k` of constructor `c` of `d` starts with a
    /// parameter that a use of the field is given without its being written, so
    /// that the field itself can't be an operand of `=`.
    pub(crate) fn takes_implicit(&self, d: DataId, c: usize, k: usize) -> Result<bool> {
        let g = &self.ev();
        let data = g.data(d);
        // The parameters and the fields before it, as variables.
        let env: Vec<Value> = (0..data.params().len() + k)
            .map(Value::var_unmarked)
            .collect();
        let ty = force(g, eval(g, &env, &data.ctors()[c].fields[k].1)?)?;
        Ok(matches!(ty, Value::Pi(_, icit, ..) if icit != Icit::Explicit))
    }

    /// The note that says why `d`, written `shown`, has no generated `ext`, for
    /// the message when source names one that doesn't exist.
    #[cold]
    pub(crate) fn ext_refusal(&self, d: DataId, shown: &str) -> Option<String> {
        let why = self.why_no_ext(d)?;
        Some(format!(
            "`{shown}` has no generated `ext` (two values are equal when their fields are): {why}"
        ))
    }

    /// The conditions of [`Self::derive_record_ext`], and of the plan it asks
    /// for, that `d` doesn't meet. `None` where none of them says it.
    fn why_no_ext(&self, d: DataId) -> Option<String> {
        let data = self.kernel.data(d);
        if self.is_interface(d) {
            return Some("it is an interface".to_string());
        }
        if data.sort() == Sort::Prop {
            return Some(
                "it is a proposition, and two proofs of one are always equal: `byComputing` \
                 proves it"
                    .to_string(),
            );
        }
        if data.ctors().len() != 1 {
            return Some(format!(
                "it is made only for a type with one constructor, and this one has {}. Split both \
                 values with `cases` or a `match`",
                data.ctors().len()
            ));
        }
        if !data.indices().is_empty() {
            return Some("its type has indices, for which it isn't made".to_string());
        }
        let ctor = &data.ctors()[0];
        for (k, (field, ty)) in ctor.fields.iter().enumerate() {
            let mut earlier = (0..k).filter(|j| ty.mentions(k - 1 - j));
            if ctor.field_sorts[k] == Sort::Prop {
                if let Some(j) = earlier.find(|j| ctor.field_sorts[*j] == Sort::Prop) {
                    return Some(format!(
                        "what its field `{field}` proves is about `{}`, a proof field before it, \
                         for which it isn't made",
                        ctor.fields[j].0
                    ));
                }
            } else if let Some(j) = earlier.next() {
                return Some(format!(
                    "the type of its field `{field}` depends on `{}`, a field before it, so the \
                     two values' `{field}` can have different types, and `=` can't be written \
                     between them. Take both values apart with a `match`",
                    ctor.fields[j].0
                ));
            } else if self.takes_implicit(d, 0, k).unwrap_or(false) {
                return Some(format!(
                    "the type of its field `{field}` starts with an implicit parameter, which \
                     every use of the field is given an argument for, so `=` can't be written \
                     between the two values' `{field}`. Take both values apart with a `match`"
                ));
            }
        }
        None
    }

    /// Whether the module declares `T.ext` for the item being checked.
    pub(crate) fn declares_ext(&self) -> bool {
        let Some(item) = self.unit.module.item else {
            return false;
        };
        self.module_declares(&format!("{}.ext", self.unit.module.items[item].name))
    }

    /// The signature and the equation of `T.ext`.
    fn ext_source(&self, d: DataId, kinds: &[crate::derive::Field]) -> (Decl, Decl) {
        let data = self.kernel.data(d);
        let ty_name = self.relative_to_root(data.name());
        let ty_exact = self.exact_type(d);
        let span = data.span();
        let n = |text: &str| ast::Name {
            text: text.to_string(),
            span,
        };
        let var = |text: &str| Expr::Var(n(text));
        let eq = |a: Expr, b: Expr| Expr::Binary(BinOp::Eq, Box::new(a), Box::new(b), span);
        let pi = |x: &str, implicit: bool, dom: Expr, cod: Expr| Expr::Pi {
            name: n(x),
            implicit,
            auto: false,
            dom: Box::new(dom),
            cod: Box::new(cod),
            span,
        };
        let np = data.params().len();
        let ctor = &data.ctors()[0];
        let count = ctor.fields.len();
        let params: Vec<String> = data.params().iter().map(|(x, _)| x.to_string()).collect();
        let mut taken: Vec<String> = params.clone();
        let mut fresh = |base: String| {
            let mut name = base;
            while taken.contains(&name) {
                name.push('\'');
            }
            taken.push(name.clone());
            name
        };
        let (x, y) = (fresh("x".into()), fresh("y".into()));
        let data_fields: Vec<usize> = (0..count)
            .filter(|k| kinds[*k] != crate::derive::Field::Proof)
            .collect();
        let hyps: Vec<(usize, String)> = data_fields
            .iter()
            .map(|&k| (k, fresh(format!("{}Eq", ctor.fields[k].0))))
            .collect();
        let hyp = |k: usize| {
            hyps.iter()
                .find(|(j, _)| *j == k)
                .map(|(_, h)| h.clone())
                .expect("a data field")
        };
        let this = (0..np).fold(var(&ty_exact), |f, j| {
            let arg = var(&params[j]);
            let arg = if data.auto_params().get(j) == Some(&true) {
                Expr::NamedArg(n(&params[j]), Box::new(arg), span, Bracket::Square)
            } else {
                arg
            };
            Expr::App(Box::new(f), Box::new(arg))
        });
        // [p: _] -> … -> (x y : T p…) -> (fEq : x.f = y.f) -> … -> x = y
        let mut ty = eq(var(&x), var(&y));
        for &k in data_fields.iter().rev() {
            let field = n(&ctor.fields[k].0);
            let left = Expr::Field(Box::new(var(&x)), field.clone(), NodeId::fresh());
            let right = Expr::Field(Box::new(var(&y)), field, NodeId::fresh());
            ty = pi(&hyp(k), false, eq(left, right), ty);
        }
        for who in [&y, &x] {
            ty = Expr::Pi {
                name: n(who),
                implicit: false,
                auto: false,
                dom: Box::new(this.clone()),
                cod: Box::new(ty),
                span,
            };
        }
        for p in params.iter().rev() {
            ty = pi(p, true, Expr::Hole(span), ty);
        }
        let name = n(&format!("{ty_name}.ext"));
        let signature = Decl::Signature {
            name: name.clone(),
            ty,
            theorem: true,
            export: false,
            synonym: false,
            instance: false,
            decreasing: None,
            opaque: false,
            unfolding: Vec::new(),
            defaults: Vec::new(),
            attrs: Vec::new(),
            syntax_error: None,
            span,
        };
        let a = |k: usize| format!("%a{k}");
        let b = |k: usize| format!("%b{k}");
        let is_proof: Vec<bool> = kinds
            .iter()
            .map(|k| *k == crate::derive::Field::Proof)
            .collect();
        let proof = fields_equal(
            span,
            &format!("{ty_name}.{}", ctor.name),
            ctor,
            &format!("{ty_name}.%{}", ctor.name),
            &is_proof,
            np,
            &this,
            &a,
            &b,
            &|k| var(&hyp(k)),
            &|j| params[j].clone(),
        );
        let ctor_name = format!("{ty_name}.{}", ctor.name);
        let pattern = |f: &dyn Fn(usize) -> String| {
            Pattern::Ctor(
                n(&ctor_name),
                crate::derive::field_patterns(ctor, span, f),
                span,
            )
        };
        let mut patterns = vec![pattern(&a), pattern(&b)];
        patterns.extend(data_fields.iter().map(|&k| Pattern::Var(n(&hyp(k)))));
        let equation = Decl::Equation {
            guard: None,
            name,
            patterns,
            rhs: Some(proof),
            arm: None,
            span,
        };
        (signature, equation)
    }
}
