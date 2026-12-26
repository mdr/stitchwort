//! A derived index for each enumeration, a data type whose constructors
//! have no fields (docs/proposals/enum-index.md, SW-5491, D3856-D3858):
//! a constructor's number, the number of constructors, the way back, and
//! the facts that tie them together. For `type Color = | Red | … | Violet`:
//!
//! ```text
//! def Color.index (c: Color): Nat := Color.%tag c     -- 0 for Red; `0` with one constructor
//! def Color.count: Nat := 6
//! def Color.fromIndex: Nat → Option Color
//!   | 0 => Some Red  …  | 5 => Some Violet  | _ => None
//!
//! theorem Color.indexLt ∀ (c: Color): c.index < Color.count
//! theorem Color.fromIndexIndex ∀ (c: Color): Color.fromIndex c.index = Some c
//! theorem Color.indexFromIndex ∀ (i: Nat) (c: Color) (h: Color.fromIndex i = Some c): c.index = i
//! theorem Color.fromIndexBelow ∀ (i: Nat) (h: i < Color.count): Color.fromIndex i ≠ None
//! theorem Color.indexInjective ∀ (a b: Color) (h: a.index = b.index): a = b
//! theorem Color.lessIndex ∀ (a b: Color): a < b ↔ a.index < b.index
//! theorem Color.allLength: (Finite.all: List Color).length = Color.count
//!
//! def Color.after (c: Color) (k: Nat): Color := Color.%at ((c.index + k) % Color.count)
//! def Color.before (c: Color) (k: Nat): Color := c.after (Color.count - k % Color.count)
//! theorem Color.afterIndex ∀ (c: Color) (k: Nat): (c.after k).index = (c.index + k) % Color.count
//! theorem Color.afterCount, afterZero, afterAfter, afterMod, beforeIndex,
//!   beforeZero, beforeAfter, afterBefore   -- stepping round, by `Nat/Cycle.sw`
//! ```
//!
//! `Color.%at: Nat → Color` reads a number as a constructor (the first for
//! numbers at or past the count, which `after` never reaches), so that
//! stepping is total. Its two facts, `%atIndex` (below the count, the index
//! of `%at i` is `i`) and `%atIndexOf` (`%at c.index = c`), are all that the
//! std lemmas `Nat.cycle*` need: they do the arithmetic once, for any type
//! with such an index, and each derived lemma is one application of one.
//!
//! The index is the tag the derived `==` and `<` already compare
//! (`derive.rs`, `derive_ord.rs`), in declaration order, so `lessIndex` is
//! `Nat.compare`'s laws with nothing split. `indexLt` and `fromIndexIndex`
//! have an equation per constructor, each by computing (`fromIndex` at
//! constructor `k`'s number walks `k` cases, so about n²/2 steps in all);
//! `indexFromIndex` and `fromIndexBelow` one per number below the count and
//! one for the rest, where `fromIndex` is `None` and `i < count` computes to
//! `False = True`. `indexInjective` follows from `fromIndexIndex` and
//! `Some`'s injectivity, with no split. None of them uses the `cases`
//! tactic, so there's no limit on the number of constructors.
//!
//! `fromIndex` is a match on the number, not `Finite.all` read at a
//! position: it needs nothing outside the core, and `allLength` says the
//! two agree in length.
//!
//! Generated as source and elaborated like any theorem, so the kernel checks
//! every proof. Only for an enumeration declared in a program, without
//! parameters or indices, on its own (not defined together with other
//! types); not for the library's own types, whose lazy-loading index lists
//! names from source (as for `T.ext`, `derive_ext.rs`). A module that
//! declares any of these twenty-one names for the type keeps its own and gets none
//! of them (2025 day 4's `Cell.count`). `lessIndex` is left out when the
//! type's `<` isn't the derived one, and `allLength` when its `Finite`
//! instance isn't.

use num_bigint::BigUint;
use stitchwort_core::{DataId, Sort};
use stitchwort_syntax::ast::{BinOp, Decl, Expr, NeForm, Pattern};

use crate::derive_ord::Src;
use crate::{Elaborator, Result};

type Definition = (Decl, Vec<Decl>);

/// The names derived for an enumeration `T`, as `T.name`.
pub(crate) const NAMES: &[&str] = &[
    "index",
    "count",
    "fromIndex",
    "indexLt",
    "fromIndexIndex",
    "indexFromIndex",
    "fromIndexBelow",
    "indexInjective",
    "lessIndex",
    "allLength",
    "after",
    "before",
    "afterIndex",
    "afterCount",
    "afterZero",
    "afterAfter",
    "afterMod",
    "beforeIndex",
    "beforeZero",
    "beforeAfter",
    "afterBefore",
];

/// Whether the compiler may make `T.member` with a type `T` that doesn't
/// declare it: an enumeration's [`NAMES`], a record's `ext`, and what other
/// types get.
pub fn made_with_a_type(member: &str) -> bool {
    NAMES.contains(&member) || matches!(member, "ext" | "iso" | "induct" | "All")
}

/// The `Std.Nat` lemmas the derived `after` and `before` lemmas use.
const CYCLE_LEMMAS: &[&str] = &[
    "cycleIndex",
    "cycleCount",
    "cycleNone",
    "cycleTwice",
    "cycleReduce",
    "cycleBeforeAfter",
    "cycleAfterBefore",
];

impl Elaborator {
    /// After data type `d` is admitted, with its `==`, `<` and `Finite`
    /// derived: its index, count and inverse, with their lemmas, if it's an
    /// enumeration that can have them.
    pub(crate) fn derive_data_index(&mut self, d: DataId) -> Result<()> {
        let data = self.kernel.data(d);
        if self.unit.loading_prelude
            || data.record()
            || data.sort() != Sort::Type(0)
            || !data.params().is_empty()
            || !data.indices().is_empty()
            || data.group().len() != 1
            || data.ctors().is_empty()
            || data.ctors().iter().any(|c| !c.fields.is_empty())
            || data.ctors().iter().any(|c| c.name.starts_with('%'))
        {
            return Ok(());
        }
        if self.declares_index_name() {
            return Ok(());
        }
        // The `after` and `before` lemmas are proved with the cycle lemmas
        // of std's `Nat/Cycle.sw`. A session of std's core alone (no full
        // std) legitimately lacks them, so it derives no index family; a
        // failure with them present is still a bug.
        if CYCLE_LEMMAS
            .iter()
            .any(|l| self.lookup_def(&format!("Std.Nat.{l}")).is_none())
        {
            return Ok(());
        }
        let n = data.ctors().len();
        // `index` is the tag, which the derived `==` makes for two
        // constructors or more.
        if n > 1 && !self.has_member(d, "%tag") {
            return Ok(());
        }
        let ord = self.has_member(d, "%instOrd");
        let finite = self.has_member(d, "%instFinite");
        self.clear_metas();
        let mut result = Ok(());
        for definition in self.index_source(d, ord, finite) {
            self.clear_metas();
            if result.is_ok() {
                result = self.definition(&definition.0, &definition.1);
            }
        }
        self.clear_metas();
        match result {
            Err(e) if crate::undo::fatal(&e) => Err(e),
            Err(e) => self
                .generated_failure("the enum index family", d, &"(source not kept)", &e)
                .map(drop),
            Ok(()) => Ok(()),
        }
    }

    /// Whether the module declares one of [`NAMES`] for the item being
    /// checked.
    fn declares_index_name(&self) -> bool {
        let Some(item) = self.unit.module.item else {
            return false;
        };
        let ty = &self.unit.module.items[item].name;
        (NAMES.iter()).any(|n| self.module_declares(&format!("{ty}.{n}")))
    }

    /// The source of the definitions and lemmas, each using only those
    /// before it.
    fn index_source(&self, d: DataId, ord: bool, finite: bool) -> Vec<Definition> {
        let data = self.kernel.data(d);
        let ty_name = self.relative_to_root(data.name());
        let ty_exact = self.exact_type(d);
        let s = Src { span: data.span() };
        let ctors: Vec<String> = data
            .ctors()
            .iter()
            .map(|c| format!("{ty_name}.{}", c.name))
            .collect();
        let n = ctors.len();
        let this = || s.var(&ty_exact);
        let name = |m: &str| format!("{ty_name}.{m}");
        let number = |k: usize| Expr::Num(BigUint::from(k), s.span);
        let nat = || s.var("Std.Nat");
        let option = || s.app(s.var("Std.Option"), vec![this()]);
        let some = |x: Expr| s.app(s.var("Std.Option.Some"), vec![x]);
        let none = || s.var("Std.Option.None");
        let lt = |a: Expr, b: Expr| Expr::Binary(BinOp::Lt, Box::new(a), Box::new(b), s.span);
        let index = |x: Expr| s.app(s.var(&name("index")), vec![x]);
        let count = || s.var(&name("count"));
        let from_index = |x: Expr| s.app(s.var(&name("fromIndex")), vec![x]);
        let ctor_pattern = |k: usize| Pattern::Ctor(s.n(&ctors[k]), Vec::new(), s.span);
        let var_pattern = |x: &str| Pattern::Var(s.n(x));
        let theorem = |m: &str, ty: Expr| {
            let mut signature = s.signature(&name(m), ty, false);
            if let Decl::Signature { theorem, .. } = &mut signature {
                *theorem = true;
            }
            signature
        };
        let by_computing = || s.var(crate::check::BY_COMPUTING);
        let mut out: Vec<Definition> = Vec::new();

        // index: the tag (with one constructor, 0).
        let rhs = if n > 1 {
            s.app(s.var(&name("%tag")), vec![s.var("c")])
        } else {
            number(0)
        };
        out.push((
            s.signature(&name("index"), s.arrow(this(), nat()), false),
            vec![s.equation(&name("index"), vec![var_pattern("c")], rhs)],
        ));
        out.push((
            s.signature(&name("count"), nat(), false),
            vec![s.equation(&name("count"), Vec::new(), number(n))],
        ));
        // fromIndex: `Some` of constructor `k` at `k`, `None` past them.
        let mut equations: Vec<Decl> = (0..n)
            .map(|k| {
                s.equation(
                    &name("fromIndex"),
                    vec![Pattern::Num(BigUint::from(k), s.span)],
                    some(s.var(&ctors[k])),
                )
            })
            .collect();
        equations.push(s.equation(&name("fromIndex"), vec![Pattern::Wildcard(s.span)], none()));
        out.push((
            s.signature(&name("fromIndex"), s.arrow(nat(), option()), false),
            equations,
        ));

        // A lemma about each constructor, by computing.
        let per_ctor = |m: &str, statement: Expr| -> Definition {
            (
                theorem(m, s.pi(&["c"], false, false, this(), statement)),
                (0..n)
                    .map(|k| s.equation(&name(m), vec![ctor_pattern(k)], by_computing()))
                    .collect(),
            )
        };
        out.push(per_ctor("indexLt", lt(index(s.var("c")), count())));
        out.push(per_ctor(
            "fromIndexIndex",
            s.eq(from_index(index(s.var("c"))), some(s.var("c"))),
        ));

        // indexFromIndex: at `k`, `h` is `Some C = Some c`, so `c.index` is
        // `C.index`, which is `k`; past the constructors `h` is `None = Some
        // c`.
        let ty = s.pi(
            &["i"],
            false,
            false,
            nat(),
            s.pi(
                &["c"],
                false,
                false,
                this(),
                s.pi(
                    &["h"],
                    false,
                    false,
                    s.eq(from_index(s.var("i")), some(s.var("c"))),
                    s.eq(index(s.var("c")), s.var("i")),
                ),
            ),
        );
        let get = s.typed_lam(
            "o",
            option(),
            index(s.app(s.var("Std.Option.getOrElse"), vec![s.var("o"), s.var("c")])),
        );
        let at_ctor = s.app(
            s.var("Std.Eq.flipped"),
            vec![s.app(s.var("Std.Eq.cong"), vec![get, s.var("h")])],
        );
        let impossible = |proof: Expr| s.app(s.var("Std.Void.impossible"), vec![proof]);
        let past = impossible(s.app(
            s.var("Std.Option.noneNotSome"),
            vec![s.var("c"), s.var("h")],
        ));
        // The equations of a lemma over a number `i`: one for each number
        // below the count, then one for the rest. That arm knows `i` is none
        // of the numbers, which is enough for `fromIndex i` to compute to
        // `None`; to know that it's at least `n` (`beyond`), it matches
        // `Succ` `n` times around `_`, which costs more to check.
        let numbered =
            |m: &str, rest: &[&str], at: &dyn Fn(usize) -> Expr, beyond: bool, past: Expr| {
                let mut equations: Vec<Decl> = (0..n)
                    .map(|k| {
                        let mut patterns = vec![Pattern::Num(BigUint::from(k), s.span)];
                        patterns.extend(rest.iter().map(|x| var_pattern(x)));
                        s.equation(&name(m), patterns, at(k))
                    })
                    .collect();
                let rest_pattern = if beyond {
                    (0..n).fold(Pattern::Wildcard(s.span), |p, _| {
                        Pattern::Ctor(s.n("Std.Nat.Succ"), vec![p], s.span)
                    })
                } else {
                    Pattern::Wildcard(s.span)
                };
                let mut patterns = vec![rest_pattern];
                patterns.extend(rest.iter().map(|x| var_pattern(x)));
                equations.push(s.equation(&name(m), patterns, past));
                equations
            };
        out.push((
            theorem("indexFromIndex", ty),
            numbered(
                "indexFromIndex",
                &["c", "h"],
                &|_| at_ctor.clone(),
                false,
                past,
            ),
        ));

        // fromIndexBelow: `Some C ≠ None` at `k`; past the constructors
        // `i < count` computes to `False = True`. `≠` is a function, so
        // each equation takes its argument `e`, `fromIndex i = None`.
        let ty = s.pi(
            &["i"],
            false,
            false,
            nat(),
            s.pi(
                &["h"],
                false,
                false,
                lt(s.var("i"), count()),
                Expr::Binary(
                    BinOp::Ne(NeForm::Unicode),
                    Box::new(from_index(s.var("i"))),
                    Box::new(none()),
                    s.span,
                ),
            ),
        );
        let past = impossible(s.app(s.var("Std.Bool.falseNotTrue"), vec![s.var("h")]));
        let at = |k: usize| {
            s.app(
                s.var("Std.Option.someNotNone"),
                vec![s.var(&ctors[k]), s.var("e")],
            )
        };
        out.push((
            theorem("fromIndexBelow", ty),
            numbered("fromIndexBelow", &["h", "e"], &at, true, past),
        ));

        // indexInjective: `Some a = fromIndex a.index = fromIndex b.index =
        // Some b`, then read out of `Some`.
        let ty = s.pi(
            &["a", "b"],
            false,
            false,
            this(),
            s.pi(
                &["h"],
                false,
                false,
                s.eq(index(s.var("a")), index(s.var("b"))),
                s.eq(s.var("a"), s.var("b")),
            ),
        );
        let trans = |p: Expr, q: Expr| s.app(s.var("Std.Eq.trans"), vec![p, q]);
        let round = |x: &str| s.app(s.var(&name("fromIndexIndex")), vec![s.var(x)]);
        let somes = trans(
            s.app(s.var("Std.Eq.flipped"), vec![round("a")]),
            trans(
                s.app(
                    s.var("Std.Eq.cong"),
                    vec![s.var(&name("fromIndex")), s.var("h")],
                ),
                round("b"),
            ),
        );
        let read = s.typed_lam(
            "o",
            option(),
            s.app(s.var("Std.Option.getOrElse"), vec![s.var("o"), s.var("a")]),
        );
        let proof = s.app(s.var("Std.Eq.cong"), vec![read, somes]);
        out.push((
            theorem("indexInjective", ty),
            vec![s.equation(
                &name("indexInjective"),
                vec![var_pattern("a"), var_pattern("b"), var_pattern("h")],
                proof,
            )],
        ));

        // lessIndex: the derived `<` is `Nat.compare` of the tags; with one
        // constructor, both sides compute to `Equal = Less`.
        if ord {
            let ty = s.pi(
                &["a", "b"],
                false,
                false,
                this(),
                s.app(
                    s.var("Std.Iff"),
                    vec![
                        lt(s.var("a"), s.var("b")),
                        lt(index(s.var("a")), index(s.var("b"))),
                    ],
                ),
            );
            // With one constructor, `a` and `b` are matched, as the derived
            // `<` matches both values.
            let (a, b) = if n > 1 {
                (s.var("a"), s.var("b"))
            } else {
                (s.var(&ctors[0]), s.var(&ctors[0]))
            };
            let law = |m: &str| {
                s.lam(
                    &["h"],
                    s.app(
                        s.var(m),
                        vec![index(a.clone()), index(b.clone()), s.var("h")],
                    ),
                )
            };
            let proof = Expr::Record {
                base: None,
                fields: vec![
                    (s.n("forward"), law("Std.Nat.lessOfCompare")),
                    (s.n("backward"), law("Std.Nat.compareOfLess")),
                ],
                span: s.span,
            };
            let patterns = if n > 1 {
                vec![var_pattern("a"), var_pattern("b")]
            } else {
                vec![ctor_pattern(0), ctor_pattern(0)]
            };
            out.push((
                theorem("lessIndex", ty),
                vec![s.equation(&name("lessIndex"), patterns, proof)],
            ));
        }

        // allLength: the derived list is the constructors.
        if finite {
            let all = Expr::Ann(
                Box::new(s.var("Std.Finite.all")),
                Box::new(s.app(s.var("Std.List"), vec![this()])),
                s.span,
            );
            let ty = s.eq(s.app(s.var("Std.List.length"), vec![all]), count());
            out.push((
                theorem("allLength", ty),
                vec![s.equation(&name("allLength"), Vec::new(), by_computing())],
            ));
        }
        // after and before: `c.after k` is the constructor numbered `(c.index
        // + k) % count`, read by `%at`, which is total (past the
        // constructors it gives the first, which no use reaches). `before`
        // is `after` the rest of the way round.
        let mut equations: Vec<Decl> = (0..n)
            .map(|k| {
                s.equation(
                    &name("%at"),
                    vec![Pattern::Num(BigUint::from(k), s.span)],
                    s.var(&ctors[k]),
                )
            })
            .collect();
        equations.push(s.equation(
            &name("%at"),
            vec![Pattern::Wildcard(s.span)],
            s.var(&ctors[0]),
        ));
        out.push((
            s.signature(&name("%at"), s.arrow(nat(), this()), false),
            equations,
        ));
        let past = impossible(s.app(s.var("Std.Bool.falseNotTrue"), vec![s.var("h")]));
        let ty = s.pi(
            &["i"],
            false,
            false,
            nat(),
            s.pi(
                &["h"],
                false,
                false,
                lt(s.var("i"), count()),
                s.eq(
                    index(s.app(s.var(&name("%at")), vec![s.var("i")])),
                    s.var("i"),
                ),
            ),
        );
        out.push((
            theorem("%atIndex", ty),
            numbered("%atIndex", &["h"], &|_| by_computing(), true, past),
        ));
        out.push(per_ctor(
            "%atIndexOf",
            s.eq(
                s.app(s.var(&name("%at")), vec![index(s.var("c"))]),
                s.var("c"),
            ),
        ));
        let add = |a: Expr, b: Expr| Expr::Binary(BinOp::Add, Box::new(a), Box::new(b), s.span);
        let sub = |a: Expr, b: Expr| Expr::Binary(BinOp::Sub, Box::new(a), Box::new(b), s.span);
        let modulo = |a: Expr, b: Expr| Expr::Binary(BinOp::Mod, Box::new(a), Box::new(b), s.span);
        let after = |c: Expr, k: Expr| s.app(s.var(&name("after")), vec![c, k]);
        let before = |c: Expr, k: Expr| s.app(s.var(&name("before")), vec![c, k]);
        let (c, j, k) = (|| s.var("c"), || s.var("j"), || s.var("k"));
        out.push((
            s.signature(
                &name("after"),
                s.arrow(this(), s.arrow(nat(), this())),
                false,
            ),
            vec![s.equation(
                &name("after"),
                vec![var_pattern("c"), var_pattern("k")],
                s.app(
                    s.var(&name("%at")),
                    vec![modulo(add(index(c()), k()), count())],
                ),
            )],
        ));
        out.push((
            s.signature(
                &name("before"),
                s.arrow(this(), s.arrow(nat(), this())),
                false,
            ),
            vec![s.equation(
                &name("before"),
                vec![var_pattern("c"), var_pattern("k")],
                after(c(), sub(count(), modulo(k(), count()))),
            )],
        ));
        // The std lemmas of `Nat/Cycle.sw`, at this type's index, `%at` and
        // count.
        let cycle = |lemma: &str, args: &[&str], rest: Vec<Expr>| {
            let mut all = vec![s.var(&name("index")), s.var(&name("%at")), count()];
            for a in args {
                all.push(match *a {
                    "ok" => s.app(s.var("Std.Nat.succNotZero"), vec![number(n - 1)]),
                    "lt" => s.var(&name("indexLt")),
                    "indexAt" => s.var(&name("%atIndex")),
                    _ => s.var(&name("%atIndexOf")),
                });
            }
            all.extend(rest);
            s.app(s.var(&format!("Std.Nat.{lemma}")), all)
        };
        let step = |m: &str, vars: &[(&str, bool)], statement: Expr, proof: Expr| {
            let mut ty = statement;
            for (v, is_this) in vars.iter().rev() {
                ty = s.pi(
                    &[*v],
                    false,
                    false,
                    if *is_this { this() } else { nat() },
                    ty,
                );
            }
            let patterns = vars.iter().map(|(v, _)| var_pattern(v)).collect();
            (theorem(m, ty), vec![s.equation(&name(m), patterns, proof)])
        };
        let ck = [("c", true), ("k", false)];
        let cjk = [("c", true), ("j", false), ("k", false)];
        out.push(step(
            "afterIndex",
            &ck,
            s.eq(
                index(after(c(), k())),
                modulo(add(index(c()), k()), count()),
            ),
            cycle("cycleIndex", &["ok", "indexAt"], vec![c(), k()]),
        ));
        out.push(step(
            "afterCount",
            &[("c", true)],
            s.eq(after(c(), count()), c()),
            cycle("cycleCount", &["lt", "atIndex"], vec![c()]),
        ));
        out.push(step(
            "afterZero",
            &[("c", true)],
            s.eq(after(c(), number(0)), c()),
            cycle("cycleNone", &["lt", "atIndex"], vec![c()]),
        ));
        out.push(step(
            "afterAfter",
            &cjk,
            s.eq(after(after(c(), j()), k()), after(c(), add(j(), k()))),
            cycle("cycleTwice", &["ok", "indexAt"], vec![c(), j(), k()]),
        ));
        out.push(step(
            "afterMod",
            &ck,
            s.eq(after(c(), modulo(k(), count())), after(c(), k())),
            cycle("cycleReduce", &[], vec![c(), k()]),
        ));
        out.push(step(
            "beforeIndex",
            &ck,
            s.eq(
                index(before(c(), k())),
                modulo(add(index(c()), sub(count(), modulo(k(), count()))), count()),
            ),
            cycle(
                "cycleIndex",
                &["ok", "indexAt"],
                vec![c(), sub(count(), modulo(k(), count()))],
            ),
        ));
        out.push(step(
            "beforeZero",
            &[("c", true)],
            s.eq(before(c(), number(0)), c()),
            cycle("cycleCount", &["lt", "atIndex"], vec![c()]),
        ));
        out.push(step(
            "beforeAfter",
            &ck,
            s.eq(before(after(c(), k()), k()), c()),
            cycle(
                "cycleBeforeAfter",
                &["ok", "lt", "indexAt", "atIndex"],
                vec![c(), k()],
            ),
        ));
        out.push(step(
            "afterBefore",
            &ck,
            s.eq(after(before(c(), k()), k()), c()),
            cycle(
                "cycleAfterBefore",
                &["ok", "lt", "indexAt", "atIndex"],
                vec![c(), k()],
            ),
        ));
        out
    }
}
