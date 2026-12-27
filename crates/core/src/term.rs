//! Core terms: the small, explicit language the kernel checks. See `docs/core.md`.

use crate::ev::Ev;
use std::rc::Rc;

use num_bigint::BigUint;
use stitchwort_syntax::Span;

use crate::budget::Result;
use crate::chars::Chars;

pub type Name = Rc<str>;

/// The name of the first binder of a `J` motive the elaborator built
/// ([`Term::transport`]). It starts with `%`, as the compiler's own names
/// do, so where it is shown as a name it reads as `y`.
pub const TRANSPORT: &str = "%y.transport";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefId(pub usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DataId(pub usize);

/// A universe: `Prop`, or `Type i`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    Prop,
    Type(u32),
}

/// The largest universe level: `Type MAX_LEVEL` is the top universe
/// (docs/core.md, "Universes"). It has no universe above it, so it is never
/// a term: [`Sort::succ`] refuses it. No level the kernel handles is above
/// it. It is `u16::MAX`, far below `u32::MAX`, so a sum or even a product
/// of two levels fits in a `u32` (SW-902: an unchecked `i + 1` at
/// `u32::MAX` once made `Type 4294967295 : Type 0`).
pub const MAX_LEVEL: u32 = u16::MAX as u32;

impl Sort {
    /// The universe this universe lives in, if there is one: `None` for
    /// `Type MAX_LEVEL` (and any level above it, which the kernel never
    /// admits). Never saturates: `Type MAX : Type MAX` would be as unsound
    /// as `Type : Type`.
    pub fn succ(self) -> Option<Sort> {
        match self {
            Sort::Prop => Some(Sort::Type(0)),
            Sort::Type(i) if i < MAX_LEVEL => Some(Sort::Type(i + 1)),
            Sort::Type(_) => None,
        }
    }

    /// Whether this universe's level is at most [`MAX_LEVEL`].
    pub fn in_range(self) -> bool {
        self.level() <= MAX_LEVEL
    }

    fn level(self) -> u32 {
        match self {
            Sort::Prop => 0,
            Sort::Type(i) => i,
        }
    }

    /// The universe of a pure `(x : A) -> B` with `A : dom` and `B : cod`.
    /// `Prop` is impredicative: if `B` is a proposition, so is the function type.
    pub fn pi(dom: Sort, cod: Sort) -> Sort {
        match cod {
            Sort::Prop => Sort::Prop,
            Sort::Type(_) => Sort::Type(dom.level().max(cod.level())),
        }
    }

    /// Whether a constructor field whose type is in `self` may appear in a data
    /// type declared in `data`.
    pub fn fits_in(self, data: Sort) -> bool {
        match (self, data) {
            (_, Sort::Prop) | (Sort::Prop, _) => true,
            (Sort::Type(i), Sort::Type(j)) => i <= j,
        }
    }
}

/// One of the quotient term formers (docs/proposals/map-equality.md §7):
/// `Quot A R`, `Quot.mk [A] [R] a`, `Quot.lift [A] [R] [B] f h q`,
/// `Quot.ind [A] [R] [P] h q` and `Quot.sound [A] [R] [x] [y] r`. Each has a
/// fixed number of arguments, the bracketed ones included ([`QuotForm::arity`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QuotForm {
    Type,
    Mk,
    Lift,
    Ind,
    Sound,
}

impl QuotForm {
    pub const ALL: [QuotForm; 5] = [
        QuotForm::Type,
        QuotForm::Mk,
        QuotForm::Lift,
        QuotForm::Ind,
        QuotForm::Sound,
    ];

    /// How many arguments the form takes, the implicit ones included.
    pub fn arity(self) -> usize {
        match self {
            QuotForm::Type => 2,
            QuotForm::Mk => 3,
            QuotForm::Lift => 6,
            QuotForm::Ind => 5,
            QuotForm::Sound => 5,
        }
    }

    /// How many of its first arguments are implicit (`[A] [R] …`): the rest
    /// are written explicitly.
    pub fn implicit(self) -> usize {
        match self {
            QuotForm::Type => 0,
            QuotForm::Mk => 2,
            QuotForm::Lift => 3,
            QuotForm::Ind => 3,
            QuotForm::Sound => 4,
        }
    }

    /// Its surface name.
    pub fn name(self) -> &'static str {
        match self {
            QuotForm::Type => "Quot",
            QuotForm::Mk => "Quot.mk",
            QuotForm::Lift => "Quot.lift",
            QuotForm::Ind => "Quot.ind",
            QuotForm::Sound => "Quot.sound",
        }
    }

    /// The form a surface name stands for.
    pub fn from_name(name: &str) -> Option<QuotForm> {
        QuotForm::ALL.into_iter().find(|f| f.name() == name)
    }
}

/// Whether a function parameter is explicit `(x : A)`, implicit `[x : A]`, or
/// an implicit proof found automatically, `[auto x : P]`. Implicit and auto
/// arguments are filled in by the elaborator. The kernel only checks that
/// functions and applications agree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Icit {
    Explicit,
    Implicit,
    Auto,
}

impl Icit {
    /// Implicit or auto: filled in by the compiler.
    pub fn is_implicit(self) -> bool {
        self != Icit::Explicit
    }
}

/// Whether a type is a proposition, recorded where the checker will later
/// need the answer without the type at hand (docs/core.md, "Proof marks";
/// docs/proposals/full-proof-irrelevance.md §4): on a binder, the bound
/// variable is a proof; on `J` or `Quot.lift`, its result is. By
/// impredicativity (`(x: A) -> B` is a proposition exactly when `B` is) and
/// unique sorts, `f a` is a proof exactly when `f` is, and the answer
/// survives substitution, so a mark set once stays right.
///
/// The kernel derives every mark from a sort it computed itself, records it
/// in the term it returns, and refuses (`E-MALFORMED`) a term whose mark was
/// given and differs. A term the elaborator builds says [`ProofMark::Unknown`];
/// a checked term never does. Marks are determined by the rest of the
/// checked term, so hashing ignores them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum ProofMark {
    /// Not decided yet: the kernel decides it.
    #[default]
    Unknown,
    /// The type is not a proposition: data, a type or a type former.
    NotProof,
    /// The type is a proposition.
    Proof,
}

impl ProofMark {
    pub fn of_sort(s: Sort) -> ProofMark {
        ProofMark::from_bool(s == Sort::Prop)
    }

    pub fn from_bool(proof: bool) -> ProofMark {
        if proof {
            ProofMark::Proof
        } else {
            ProofMark::NotProof
        }
    }

    /// Whether it's known to be a proof: `false` for [`ProofMark::Unknown`].
    pub fn is_proof(self) -> bool {
        self == ProofMark::Proof
    }

    /// The mark for one fresh variable bound by two binders of one type,
    /// of which one may come from a term the kernel hasn't checked: the
    /// known one if only one is known. Two known marks that disagree mean
    /// the two binders' types differ, which breaks the comparison's
    /// precondition; the answer is then [`ProofMark::NotProof`], so that
    /// rule I can't fire on the variable and the mistake can only lose an
    /// equality.
    pub fn or(self, other: ProofMark) -> ProofMark {
        match (self, other) {
            (ProofMark::Unknown, m) | (m, ProofMark::Unknown) => m,
            (a, b) if a == b => a,
            _ => ProofMark::NotProof,
        }
    }

    /// `Some(answer)` when known.
    pub fn known(self) -> Option<bool> {
        match self {
            ProofMark::Unknown => None,
            ProofMark::NotProof => Some(false),
            ProofMark::Proof => Some(true),
        }
    }
}

/// Variables are de Bruijn indices: `Var(0)` is the nearest enclosing binder.
#[derive(Clone, Debug)]
pub enum Term {
    Var(usize),
    Def(DefId),
    /// A data type applied to all of its parameters.
    Data(DataId, Vec<Rc<Term>>),
    /// A constructor applied to all of its fields. The data type's parameters
    /// come from the expected type, so constructors can only be checked.
    Ctor(DataId, usize, Vec<Rc<Term>>),
    /// A number: the same as that many `Succ`s around `Zero`, stored compactly.
    Nat(Rc<BigUint>),
    /// A `List Char`, stored compactly: the same as `Cons (MkChar c rfl) …
    /// Nil` for its characters `c` (see [`crate::chars`]). Closed, but it
    /// refers to `List` and `Char` (and through `Char`, to `isScalar`) as its
    /// expansion would, so passes that collect what a term refers to count
    /// those.
    Chars(Chars),
    Sort(Sort),
    /// The mark says whether `x` is a proof: whether `A` is a proposition.
    Pi(Name, Icit, Rc<Term>, Rc<Term>, ProofMark),
    /// The mark says whether `x` is a proof: a lambda has no domain in the
    /// core, and the comparison goes under two of them with no type at hand.
    Lam(Name, Icit, Rc<Term>, ProofMark),
    App(Rc<Term>, Rc<Term>, Icit),
    Ann(Rc<Term>, Rc<Term>),
    /// `let x : A := v; b`: a transparent local definition
    /// (docs/proposals/let.md §A.2). `b` is under one binder, `x`, which
    /// stands for `v` itself, not an unknown of type `A`: checking `b` may
    /// compute with it. Fields: the name, `A`, `v`, `b`, and whether running
    /// skips `v` (the slot gets the erased placeholder): when `x` is erased,
    /// `A` being a proposition or a type former by the test a parameter's
    /// erasure uses (docs/proposals/let.md §6.1 rule 5), or when `b` doesn't
    /// use `x` (a pure value nothing uses needn't be computed). The kernel
    /// decides it when it checks the `let` and records it in the term it
    /// returns, whatever it was given; it's determined by the rest, so
    /// hashing ignores it. The mark says whether `x` is a proof (`A` a
    /// proposition). Use [`Term::let_`] to build one.
    Let(Name, Rc<Term>, Rc<Term>, Rc<Term>, bool, ProofMark),
    /// Pattern match on a variable of data type `DataId`, with one branch per
    /// constructor, in declaration order. Only appears at the top of a
    /// definition's body (after its parameters), forming a case tree.
    Case(usize, DataId, Rc<[Branch]>),
    /// Match variable `x : Nat` against numbers: the arm whose number it is,
    /// or else the default. The numbers are in strictly increasing order, and
    /// there's at least one. Only appears where `Case` may.
    NumCase(usize, Rc<[NumArm]>, Rc<Term>),
    /// `a = b`. The type of `a` and `b` is filled in by the checker.
    Eq(Option<Rc<Term>>, Rc<Term>, Rc<Term>),
    Refl,
    /// `J motive base proof`: transport along an equality. The mark says
    /// whether the result is a proof (the motive's body a proposition).
    /// When it's data (a cast), the kernel annotates the proof with its
    /// equation, `(p : x = y)`, whose sides are the cast's two ends
    /// ([`Term::j_ends`]): rule K compares them (docs/core.md, "The
    /// equality rule").
    J(Rc<Term>, Rc<Term>, Rc<Term>, ProofMark),
    /// `t.i`: field `i` of `t`, a value of data type `DataId`, which must
    /// have eta ([`crate::globals::Data::eta`]; docs/proposals/record-eta.md
    /// §6.2). Like Lean's and Rocq's primitive projections it doesn't store
    /// the type's parameters: its type comes from `t`'s, inferred, which
    /// must be `DataId` itself applied to them. It computes on a constructor
    /// and is stuck (`Elim::Proj`) on anything else.
    Proj(DataId, usize, Rc<Term>),
    /// A quotient form applied to all of its arguments, implicit ones
    /// included (docs/proposals/map-equality.md §7.1, D860). The flag is
    /// D921's erasure flag: for `Quot.mk`, whether the representative is
    /// erased when running (`A` a sort or a type former); for `Quot.lift`,
    /// whether the result is (`B` a proposition or a type former); `false`
    /// for the other forms. Like `let`'s, the kernel recomputes it when it
    /// checks the term, whatever it was given, and hashing ignores it. Use
    /// [`Term::quot`] to build one. The mark says whether the result is a
    /// proof: for `Quot.lift`, `B` a proposition; `Quot.ind` and
    /// `Quot.sound` always, the other forms never.
    Quot(QuotForm, Vec<Rc<Term>>, bool, ProofMark),
    /// A source location, for error messages. Ignored by evaluation.
    Loc(Span, Rc<Term>),
    /// A metavariable: an unknown the elaborator solves by unification. Never
    /// reaches the kernel, which only checks complete terms.
    Meta(usize),
}

/// Freeing a term frees its sub-terms without recursing, however deeply they
/// nest (a long list literal is a long chain of `Ctor`s): the sub-terms this
/// is the last owner of are taken out onto a work list and freed one at a
/// time. Rust frees nested data recursively by default, which would overflow
/// the stack.
impl Drop for Term {
    fn drop(&mut self) {
        if !has_unique_child(self) {
            return; // freeing it only decrements its children's counts
        }
        let Ok(leaf) = LEAF.try_with(Rc::clone) else {
            return; // the thread is ending
        };
        let mut free = |pending: &mut Vec<Rc<Term>>| {
            take_children(self, &leaf, pending);
            while let Some(child) = pending.pop() {
                if let Ok(mut term) = Rc::try_unwrap(child) {
                    take_children(&mut term, &leaf, pending);
                }
            }
        };
        // Freeing never starts another free that needs the shared work list
        // (everything it frees has had its children taken), but if it ever
        // did, a local one would do.
        let shared = FREEING.try_with(|p| match p.try_borrow_mut() {
            Ok(mut p) => {
                free(&mut p);
                true
            }
            Err(_) => false,
        });
        if shared != Ok(true) {
            free(&mut Vec::new());
        }
    }
}

thread_local! {
    /// What a taken-apart term's children are replaced with.
    static LEAF: Rc<Term> = Rc::new(Term::Refl);
    /// The work list for freeing, kept between uses.
    static FREEING: std::cell::RefCell<Vec<Rc<Term>>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn has_unique_child(term: &Term) -> bool {
    let unique = |t: &Rc<Term>| Rc::strong_count(t) == 1;
    match term {
        Term::Pi(_, _, a, b, _) | Term::App(a, b, _) | Term::Ann(a, b) => unique(a) || unique(b),
        Term::Lam(_, _, b, _) | Term::Loc(_, b) | Term::Proj(_, _, b) => unique(b),
        Term::Let(_, a, v, b, _, _) => unique(a) || unique(v) || unique(b),
        Term::Data(_, args) | Term::Ctor(_, _, args) | Term::Quot(_, args, _, _) => {
            args.iter().any(unique)
        }
        Term::Eq(ty, a, b) => ty.as_ref().is_some_and(unique) || unique(a) || unique(b),
        Term::J(m, b, p, _) => unique(m) || unique(b) || unique(p),
        Term::Case(_, _, branches) => {
            Rc::strong_count(branches) == 1
                && branches.iter().any(|b| b.body.as_ref().is_some_and(unique))
        }
        Term::NumCase(_, arms, default) => {
            unique(default) || (Rc::strong_count(arms) == 1 && arms.iter().any(|a| unique(&a.body)))
        }
        Term::Var(_)
        | Term::Def(_)
        | Term::Nat(_)
        | Term::Chars(_)
        | Term::Sort(_)
        | Term::Refl
        | Term::Meta(_) => false,
    }
}

/// Moves `term`'s sub-terms onto `pending`, leaving `leaf` in their place.
fn take_children(term: &mut Term, leaf: &Rc<Term>, pending: &mut Vec<Rc<Term>>) {
    let mut take = |t: &mut Rc<Term>| pending.push(std::mem::replace(t, leaf.clone()));
    match term {
        Term::Pi(_, _, a, b, _) | Term::App(a, b, _) | Term::Ann(a, b) => {
            take(a);
            take(b);
        }
        Term::Lam(_, _, b, _) | Term::Loc(_, b) | Term::Proj(_, _, b) => take(b),
        Term::Let(_, a, v, b, _, _) => {
            take(a);
            take(v);
            take(b);
        }
        Term::Data(_, args) | Term::Ctor(_, _, args) | Term::Quot(_, args, _, _) => {
            pending.append(args)
        }
        Term::Eq(ty, a, b) => {
            if let Some(ty) = ty {
                take(ty);
            }
            take(a);
            take(b);
        }
        Term::J(m, b, p, _) => {
            take(m);
            take(b);
            take(p);
        }
        Term::Case(_, _, branches) => {
            if let Some(branches) = Rc::get_mut(branches) {
                for branch in branches {
                    if let Some(body) = &mut branch.body {
                        take(body);
                    }
                }
            }
        }
        Term::NumCase(_, arms, default) => {
            if let Some(arms) = Rc::get_mut(arms) {
                for arm in arms {
                    take(&mut arm.body);
                }
            }
            take(default);
        }
        Term::Var(_)
        | Term::Def(_)
        | Term::Nat(_)
        | Term::Chars(_)
        | Term::Sort(_)
        | Term::Refl
        | Term::Meta(_) => {}
    }
}

#[derive(Clone, Debug)]
pub struct Branch {
    /// Names of the constructor's fields, bound in `body`.
    pub names: Vec<Name>,
    /// `None` for an impossible branch: one whose constructor can.t have
    /// the scrutinee.s indices (docs/proposals/indexed-families.md
    /// §6.3.5). The kernel checks which branches are impossible.
    pub body: Option<Rc<Term>>,
}

/// One arm of a `NumCase`: taken when the variable is `value`.
#[derive(Clone, Debug)]
pub struct NumArm {
    pub value: Rc<BigUint>,
    pub body: Rc<Term>,
}

impl Term {
    pub fn strip_loc(&self) -> &Term {
        let mut term = self;
        while let Term::Loc(_, inner) = term {
            term = inner;
        }
        term
    }

    /// The text a list of characters written out in full is (`['a', 'b']`):
    /// the runtimes make `MkText` of one when they compile it, not when it
    /// runs, so it costs nothing in `f.time`. `None` for any other list.
    pub fn literal_text(&self) -> Option<String> {
        let mut text = String::new();
        let mut list = self.strip_loc();
        loop {
            match list {
                Term::Chars(rest) => {
                    text.extend(rest.as_slice());
                    return Some(text);
                }
                Term::Ctor(_, 0, args) if args.is_empty() => return Some(text),
                Term::Ctor(_, 1, args) if args.len() == 2 => {
                    let Term::Ctor(_, 0, fields) = args[0].strip_loc() else {
                        return None;
                    };
                    let Term::Nat(code) = fields.first()?.strip_loc() else {
                        return None;
                    };
                    text.push(u32::try_from(&**code).ok().and_then(char::from_u32)?);
                    list = args[1].strip_loc();
                }
                _ => return None,
            }
        }
    }

    /// Every sub-term the evaluator may evaluate is behind its own `Rc`, so it
    /// can hold on to it while evaluating (see `value.rs`).
    pub fn data(d: DataId, args: Vec<Term>) -> Term {
        Term::Data(d, args.into_iter().map(Rc::new).collect())
    }

    pub fn ctor(d: DataId, c: usize, fields: Vec<Term>) -> Term {
        Term::Ctor(d, c, fields.into_iter().map(Rc::new).collect())
    }

    /// A quotient form applied to `args`, not marked erased: the kernel
    /// marks it when it checks it.
    pub fn quot(form: QuotForm, args: Vec<Term>) -> Term {
        Term::Quot(
            form,
            args.into_iter().map(Rc::new).collect(),
            false,
            ProofMark::Unknown,
        )
    }

    /// `let x : ty := value; body`, not marked erased: the kernel marks it
    /// when it checks it.
    pub fn let_(x: Name, ty: Term, value: Term, body: Term) -> Term {
        Term::Let(
            x,
            Rc::new(ty),
            Rc::new(value),
            Rc::new(body),
            false,
            ProofMark::Unknown,
        )
    }

    /// Projection `t.i` of a type whose constructor has `fields` fields, as
    /// the match it means, `(x => match x with | C f₀ … => fᵢ) t`: for back
    /// ends that compile matches and have no field access of their own.
    pub fn proj_as_match(d: DataId, i: usize, fields: usize, t: Rc<Term>) -> Term {
        let names = (0..fields).map(|k| Name::from(format!("%f{k}"))).collect();
        let case = Term::Case(
            0,
            d,
            Rc::from([Branch {
                names,
                body: Some(Rc::new(Term::Var(fields - 1 - i))),
            }]),
        );
        Term::App(
            Rc::new(Term::Lam(
                Name::from("%r"),
                Icit::Explicit,
                Rc::new(case),
                ProofMark::Unknown,
            )),
            t,
            Icit::Explicit,
        )
    }

    pub fn app(f: Term, a: Term) -> Term {
        Term::App(Rc::new(f), Rc::new(a), Icit::Explicit)
    }

    pub fn app_icit(f: Term, a: Term, icit: Icit) -> Term {
        Term::App(Rc::new(f), Rc::new(a), icit)
    }

    /// Splits `f a b c` into `f` and `[a, b, c]`, looking through locations.
    pub fn spine(&self) -> (&Term, Vec<&Term>) {
        let mut args = Vec::new();
        let mut head = self.strip_loc();
        while let Term::App(f, a, _) = head {
            args.push(a.as_ref());
            head = f.strip_loc();
        }
        args.reverse();
        (head, args)
    }

    /// [`spine`](Self::spine), keeping how each argument is passed.
    pub fn spine_icit(&self) -> (&Term, Vec<(&Term, Icit)>) {
        let mut args = Vec::new();
        let mut head = self.strip_loc();
        while let Term::App(f, a, icit) = head {
            args.push((a.as_ref(), *icit));
            head = f.strip_loc();
        }
        args.reverse();
        (head, args)
    }

    /// The body under the first `n` lambdas.
    pub fn peel_lams(&self, n: usize) -> &Term {
        let mut term = self.strip_loc();
        for _ in 0..n {
            match term {
                Term::Lam(_, _, body, _) => term = body.strip_loc(),
                _ => panic!("internal error: expected {n} lambdas"),
            }
        }
        term
    }

    /// The ends a cast carries: for the proof `(p : x = y)` of a `J`, the
    /// type of `x` and `y`, and them; `None` for a proof that isn't
    /// annotated with an equation whose type is filled in.
    pub fn j_ends(proof: &Term) -> Option<(&Rc<Term>, &Rc<Term>, &Rc<Term>)> {
        let Term::Ann(_, eq) = proof.strip_loc() else {
            return None;
        };
        match eq.strip_loc() {
            Term::Eq(Some(ty), x, y) => Some((ty, x, y)),
            _ => None,
        }
    }

    /// A `J` the elaborator builds (a rewrite, a transport, a cast), not
    /// one written in the source: its motive's first binder is called
    /// [`TRANSPORT`], which no source name can be, so messages can show it
    /// by what it transports rather than as a `J` the reader never wrote.
    /// Binder names are left out of evaluation, comparison and hashing, so
    /// the mark changes nothing else; it lasts as long as the motive's
    /// binder does, through evaluation and reading back. A motive that
    /// isn't a lambda is left unmarked.
    pub fn transport(
        motive: impl Into<Rc<Term>>,
        base: impl Into<Rc<Term>>,
        proof: impl Into<Rc<Term>>,
        mark: ProofMark,
    ) -> Term {
        let motive = motive.into();
        let motive = match &*motive {
            Term::Lam(_, icit, body, m) => {
                Rc::new(Term::Lam(TRANSPORT.into(), *icit, body.clone(), *m))
            }
            _ => motive,
        };
        Term::J(motive, base.into(), proof.into(), mark)
    }

    /// Whether this `J`'s motive carries [`Term::transport`]'s mark.
    pub fn is_transport_motive(motive: &Term) -> bool {
        matches!(motive.strip_loc(), Term::Lam(x, ..) if &**x == TRANSPORT)
    }

    /// `strip_loc`, keeping the `Rc`.
    pub fn strip_loc_rc(term: &Rc<Term>) -> Rc<Term> {
        let mut term = term;
        while let Term::Loc(_, inner) = &**term {
            term = inner;
        }
        term.clone()
    }

    /// `peel_lams`, keeping the `Rc`.
    pub fn peel_lams_rc(term: &Rc<Term>, n: usize) -> Rc<Term> {
        let mut term = Term::strip_loc_rc(term);
        for _ in 0..n {
            term = match &*term {
                Term::Lam(_, _, body, _) => Term::strip_loc_rc(body),
                _ => panic!("internal error: expected {n} lambdas"),
            };
        }
        term
    }

    /// Whether this type, after all its arrows, is a sort: the type of a
    /// type former (`Nat → Nat → Prop`). A program never computes one, since
    /// types are erased; the cost counter and `f.time` charge nothing for it.
    pub fn is_type_former_type(&self) -> bool {
        let mut t = self.strip_loc();
        while let Term::Pi(_, _, _, cod, _) = t {
            t = cod.strip_loc();
        }
        matches!(t, Term::Sort(_))
    }

    /// The number of leading lambdas, looking through locations: for a
    /// definition's body, its *definition-entry arity* (`Def::arity`,
    /// docs/proposals/mutual-recursion.md §5.3). Lambdas inside the case tree
    /// are part of its result, not parameters. Implicit, type and proof
    /// lambdas count. This, [`Term::peel_lams`] and [`Term::peel_lams_rc`]
    /// strip exactly the same wrappers, and nothing else counts lambdas.
    pub fn count_lams(&self) -> usize {
        let mut term = self.strip_loc();
        let mut n = 0;
        while let Term::Lam(_, _, body, _) = term {
            n += 1;
            term = body.strip_loc();
        }
        n
    }

    /// Adds `by` to every variable at or above `cutoff`, for moving a term
    /// under `by` new binders.
    pub fn shift(&self, g: &Ev, by: usize, cutoff: usize) -> Result<Term> {
        self.map_vars(g, cutoff, &|ix, cutoff| {
            if ix >= cutoff { ix + by } else { ix }
        })
    }

    /// This term, which doesn't mention variable 0, outside that variable's
    /// binder.
    pub(crate) fn unshift(&self, g: &Ev) -> Result<Term> {
        self.map_vars(g, 0, &|ix, cutoff| if ix > cutoff { ix - 1 } else { ix })
    }

    /// The body of a lambda applied to the variable `to` (an index outside
    /// the lambda): `self`, the body under the binder, with its variable 0
    /// replaced by `to` and the rest lowered by one.
    pub fn instantiate_var(&self, g: &Ev, to: usize) -> Result<Term> {
        self.map_vars(g, 0, &|ix, depth| match ix.cmp(&depth) {
            std::cmp::Ordering::Less => ix,
            std::cmp::Ordering::Equal => to + depth,
            std::cmp::Ordering::Greater => ix - 1,
        })
    }

    /// `self`, in a context with `drop` variables to remove, which sit just
    /// outside the innermost `keep` ones, with those removed and the outer
    /// variables lowered by `drop`. `None` if a removed variable occurs,
    /// except in the arguments of an unknown (`Term::Meta` applied), whose
    /// solution is assumed to ignore it: there it is replaced by the
    /// innermost variable, which is harmless.
    pub fn drop_vars(&self, g: &Ev, keep: usize, drop: usize) -> Result<Option<Term>> {
        let mut pending = vec![(self, 0)];
        while let Some((term, binders)) = pending.pop() {
            let removed = binders + keep..binders + keep + drop;
            match term {
                Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) if removed.contains(i) => {
                    return Ok(None);
                }
                Term::App(..) if term.spine_head().strip_loc().is_meta() => continue,
                _ => {}
            }
            term.for_each_child(|child, under| pending.push((child, binders + under)));
        }
        self.map_vars(g, 0, &|ix, depth| {
            if ix < depth + keep {
                ix
            } else if ix < depth + keep + drop {
                depth
            } else {
                ix - drop
            }
        })
        .map(Some)
    }

    /// The function at the head of a chain of applications, looking through
    /// locations.
    fn spine_head(&self) -> &Term {
        let mut head = self.strip_loc();
        while let Term::App(f, ..) = head {
            head = f.strip_loc();
        }
        head
    }

    fn is_meta(&self) -> bool {
        matches!(self, Term::Meta(_))
    }

    /// The body of a `let` or a lambda (`self`, under one binder) with
    /// `value` (a term outside the binder) in place of its variable, and the
    /// rest lowered by one. Unless `value` is a variable, the binder's
    /// variable must not be a `match`'s scrutinee (only a variable can be).
    pub fn instantiate(&self, g: &Ev, value: &Term) -> Result<Term> {
        if let Term::Var(to) = value.strip_loc() {
            return self.instantiate_var(g, *to);
        }
        self.map_vars_with(
            g,
            0,
            &|ix, depth| {
                Ok(match ix.cmp(&depth) {
                    std::cmp::Ordering::Less => Term::Var(ix),
                    std::cmp::Ordering::Equal => value.shift(g, depth, 0)?,
                    std::cmp::Ordering::Greater => Term::Var(ix - 1),
                })
            },
            &|ix, depth| {
                debug_assert_ne!(ix, depth, "a match on a substituted variable");
                if ix > depth { ix - 1 } else { ix }
            },
        )
    }

    /// `self` with each beta redex, `(x => body) arg`, reduced to `body` with
    /// `arg` in place of `x`. Only beta: definitions stay as they are, and
    /// `let`s aren't substituted. For messages, which show a term as the
    /// elaborator built it, where an applied lambda reads worse than the body
    /// it stands for.
    pub fn beta_normal(&self, g: &Ev) -> Result<Term> {
        self.rewrite_up(g, &mut |t| {
            let Term::App(f, a, _) = t else {
                return Ok(None);
            };
            let lambda = match f.strip_loc() {
                Term::Lam(..) => f.strip_loc(),
                Term::Ann(inner, _) if matches!(inner.strip_loc(), Term::Lam(..)) => {
                    inner.strip_loc()
                }
                _ => return Ok(None),
            };
            let Term::Lam(_, _, body, _) = lambda else {
                unreachable!("the head was checked to be a lambda")
            };
            // A `match` on the bound variable can't take a term for it (only
            // a variable, which `instantiate` handles): leave that redex.
            if !matches!(a.strip_loc(), Term::Var(_))
                && body.subterms().any(|(t, binders)| match t {
                    Term::Case(ix, ..) | Term::NumCase(ix, ..) => *ix == binders,
                    _ => false,
                })
            {
                return Ok(None);
            }
            // Substituting can put a lambda where the bound variable was
            // applied, so reduce what comes out too.
            Ok(Some(body.instantiate(g, a)?.beta_normal(g)?))
        })
    }

    /// `self` with the free variable `ix` replaced by the closed term
    /// `value`, the other variables kept. `None` if `ix` is a `match`'s
    /// scrutinee somewhere, which must stay a variable.
    pub fn replace_free(&self, g: &Ev, ix: usize, value: &Term) -> Result<Option<Term>> {
        let scrutinee = std::cell::Cell::new(false);
        let out = self.map_vars_with(
            g,
            0,
            &|i, depth| {
                Ok(if i == ix + depth {
                    value.clone()
                } else {
                    Term::Var(i)
                })
            },
            &|i, depth| {
                if i == ix + depth {
                    scrutinee.set(true);
                }
                i
            },
        )?;
        Ok((!scrutinee.get()).then_some(out))
    }

    /// Renumbers every variable: `f(ix, depth)` is the new index of variable
    /// `ix` with `depth` binders entered inside the starting point.
    fn map_vars(&self, g: &Ev, cutoff: usize, f: &dyn Fn(usize, usize) -> usize) -> Result<Term> {
        self.map_vars_with(g, cutoff, &|ix, depth| Ok(Term::Var(f(ix, depth))), f)
    }

    /// [`Term::map_vars`], with a term for each occurrence of a variable,
    /// `var(ix, depth)`, and the new index of a `match`'s scrutinee (which
    /// stays a variable), `f(ix, depth)`.
    pub fn map_vars_with(
        &self,
        g: &Ev,
        cutoff: usize,
        var: &dyn Fn(usize, usize) -> Result<Term>,
        f: &dyn Fn(usize, usize) -> usize,
    ) -> Result<Term> {
        g.machine.budget.nesting("elaborator")?;
        let go = |t: &Rc<Term>, cutoff| Ok(Rc::new(t.map_vars_with(g, cutoff, var, f)?));
        Ok(match self {
            Term::Var(ix) => var(*ix, cutoff)?,
            Term::Def(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Refl
            | Term::Meta(_) => self.clone(),
            Term::Data(d, args) => Term::Data(
                *d,
                args.iter().map(|a| go(a, cutoff)).collect::<Result<_>>()?,
            ),
            Term::Ctor(d, c, args) => Term::Ctor(
                *d,
                *c,
                args.iter().map(|a| go(a, cutoff)).collect::<Result<_>>()?,
            ),
            Term::Pi(x, i, a, b, pm) => {
                Term::Pi(x.clone(), *i, go(a, cutoff)?, go(b, cutoff + 1)?, *pm)
            }
            Term::Lam(x, i, b, pm) => Term::Lam(x.clone(), *i, go(b, cutoff + 1)?, *pm),
            Term::App(f, a, i) => Term::App(go(f, cutoff)?, go(a, cutoff)?, *i),
            Term::Ann(e, t) => Term::Ann(go(e, cutoff)?, go(t, cutoff)?),
            Term::Let(x, a, v, b, e, pm) => Term::Let(
                x.clone(),
                go(a, cutoff)?,
                go(v, cutoff)?,
                go(b, cutoff + 1)?,
                *e,
                *pm,
            ),
            Term::Case(ix, d, branches) => Term::Case(
                f(*ix, cutoff),
                *d,
                branches
                    .iter()
                    .map(|b| {
                        Ok(Branch {
                            names: b.names.clone(),
                            body: b
                                .body
                                .as_ref()
                                .map(|body| go(body, cutoff + b.names.len()))
                                .transpose()?,
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
            Term::NumCase(ix, arms, default) => Term::NumCase(
                f(*ix, cutoff),
                arms.iter()
                    .map(|a| {
                        Ok(NumArm {
                            value: a.value.clone(),
                            body: go(&a.body, cutoff)?,
                        })
                    })
                    .collect::<Result<_>>()?,
                go(default, cutoff)?,
            ),
            Term::Eq(ty, a, b) => Term::Eq(
                ty.as_ref().map(|t| go(t, cutoff)).transpose()?,
                go(a, cutoff)?,
                go(b, cutoff)?,
            ),
            Term::J(m, b, p, pm) => Term::J(go(m, cutoff)?, go(b, cutoff)?, go(p, cutoff)?, *pm),
            Term::Proj(d, i, t) => Term::Proj(*d, *i, go(t, cutoff)?),
            Term::Quot(form, args, erased, pm) => Term::Quot(
                *form,
                args.iter().map(|a| go(a, cutoff)).collect::<Result<_>>()?,
                *erased,
                *pm,
            ),
            Term::Loc(span, t) => Term::Loc(*span, go(t, cutoff)?),
        })
    }

    /// This term with every proof mark set back to [`ProofMark::Unknown`],
    /// as the elaborator writes it: what the check cache gives the kernel to
    /// check again, so that a mark stored by an older kernel is derived
    /// afresh rather than compared with what this one derives.
    pub fn without_marks(&self, g: &Ev) -> Result<Term> {
        const U: ProofMark = ProofMark::Unknown;
        self.rewrite_up(g, &mut |t| {
            Ok(match t {
                Term::Pi(x, i, a, b, pm) if *pm != U => {
                    Some(Term::Pi(x.clone(), *i, a.clone(), b.clone(), U))
                }
                Term::Lam(x, i, b, pm) if *pm != U => Some(Term::Lam(x.clone(), *i, b.clone(), U)),
                Term::Let(x, a, v, b, e, pm) if *pm != U => {
                    Some(Term::Let(x.clone(), a.clone(), v.clone(), b.clone(), *e, U))
                }
                Term::J(m, b, p, pm) if *pm != U => {
                    Some(Term::J(m.clone(), b.clone(), p.clone(), U))
                }
                Term::Quot(form, args, e, pm) if *pm != U => {
                    Some(Term::Quot(*form, args.clone(), *e, U))
                }
                _ => None,
            })
        })
    }

    /// The proof marks in this term, in the order [`Term::subterms`] meets
    /// them.
    pub fn marks(&self) -> Vec<ProofMark> {
        self.subterms()
            .filter_map(|(t, _)| match t {
                Term::Pi(.., pm)
                | Term::Lam(.., pm)
                | Term::Let(.., pm)
                | Term::J(.., pm)
                | Term::Quot(.., pm) => Some(*pm),
                _ => None,
            })
            .collect()
    }

    /// This term with `f` applied to each sub-term after its own sub-terms
    /// have been rewritten; `f` returns `None` to keep the sub-term.
    pub fn rewrite_up(
        &self,
        g: &Ev,
        f: &mut dyn FnMut(&Term) -> Result<Option<Term>>,
    ) -> Result<Term> {
        g.machine.budget.nesting("elaborator")?;
        let go = |t: &Rc<Term>, f: &mut dyn FnMut(&Term) -> Result<Option<Term>>| {
            Ok::<_, crate::budget::ResourceError>(Rc::new(t.rewrite_up(g, f)?))
        };
        let rebuilt = match self {
            Term::Var(_)
            | Term::Def(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Refl
            | Term::Meta(_) => self.clone(),
            Term::Data(d, args) => {
                Term::Data(*d, args.iter().map(|a| go(a, f)).collect::<Result<_>>()?)
            }
            Term::Ctor(d, c, args) => Term::Ctor(
                *d,
                *c,
                args.iter().map(|a| go(a, f)).collect::<Result<_>>()?,
            ),
            Term::Pi(x, i, a, b, pm) => Term::Pi(x.clone(), *i, go(a, f)?, go(b, f)?, *pm),
            Term::Lam(x, i, b, pm) => Term::Lam(x.clone(), *i, go(b, f)?, *pm),
            Term::App(h, a, i) => Term::App(go(h, f)?, go(a, f)?, *i),
            Term::Ann(e, t) => Term::Ann(go(e, f)?, go(t, f)?),
            Term::Let(x, a, v, b, e, pm) => {
                Term::Let(x.clone(), go(a, f)?, go(v, f)?, go(b, f)?, *e, *pm)
            }
            Term::Case(ix, d, branches) => Term::Case(
                *ix,
                *d,
                branches
                    .iter()
                    .map(|b| {
                        Ok(Branch {
                            names: b.names.clone(),
                            body: b.body.as_ref().map(|body| go(body, f)).transpose()?,
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
            Term::NumCase(ix, arms, default) => Term::NumCase(
                *ix,
                arms.iter()
                    .map(|a| {
                        Ok(NumArm {
                            value: a.value.clone(),
                            body: go(&a.body, f)?,
                        })
                    })
                    .collect::<Result<_>>()?,
                go(default, f)?,
            ),
            Term::Eq(ty, a, b) => Term::Eq(
                ty.as_ref().map(|t| go(t, f)).transpose()?,
                go(a, f)?,
                go(b, f)?,
            ),
            Term::J(m, b, p, pm) => Term::J(go(m, f)?, go(b, f)?, go(p, f)?, *pm),
            Term::Proj(d, i, t) => Term::Proj(*d, *i, go(t, f)?),
            Term::Quot(form, args, erased, pm) => Term::Quot(
                *form,
                args.iter().map(|a| go(a, f)).collect::<Result<_>>()?,
                *erased,
                *pm,
            ),
            Term::Loc(span, t) => Term::Loc(*span, go(t, f)?),
        };
        Ok(f(&rebuilt)?.unwrap_or(rebuilt))
    }

    /// Whether variable `ix` occurs free.
    pub fn mentions(&self, ix: usize) -> bool {
        self.subterms().any(|(t, binders)| match t {
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => *i == ix + binders,
            _ => false,
        })
    }

    /// This term and every sub-term in it, in the order a left-to-right
    /// recursive walk would visit them, each with the number of binders it's
    /// under (counted from this term). Uses a work list, not recursion, since
    /// terms can nest more deeply than recursion could follow: a long list
    /// literal is a long chain of `Ctor`s.
    pub fn subterms(&self) -> impl Iterator<Item = (&Term, usize)> {
        let mut pending = vec![(self, 0)];
        std::iter::from_fn(move || {
            let (term, binders) = pending.pop()?;
            let first = pending.len();
            term.for_each_child(|child, under| pending.push((child, binders + under)));
            pending[first..].reverse();
            Some((term, binders))
        })
    }

    /// Calls `f` on each immediate sub-term, left to right, with the number
    /// of binders it's under.
    pub fn for_each_child<'t>(&'t self, mut f: impl FnMut(&'t Term, usize)) {
        match self {
            Term::Var(_)
            | Term::Def(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Refl
            | Term::Meta(_) => {}
            Term::Data(_, args) | Term::Ctor(_, _, args) | Term::Quot(_, args, _, _) => {
                for a in args {
                    f(a, 0);
                }
            }
            Term::Pi(_, _, a, b, _) => {
                f(a, 0);
                f(b, 1);
            }
            Term::Lam(_, _, b, _) => f(b, 1),
            Term::Let(_, a, v, b, _, _) => {
                f(a, 0);
                f(v, 0);
                f(b, 1);
            }
            Term::App(a, b, _) | Term::Ann(a, b) => {
                f(a, 0);
                f(b, 0);
            }
            Term::Case(_, _, branches) => {
                for b in branches.iter() {
                    if let Some(body) = &b.body {
                        f(body, b.names.len());
                    }
                }
            }
            Term::NumCase(_, arms, default) => {
                for a in arms.iter() {
                    f(&a.body, 0);
                }
                f(default, 0);
            }
            Term::Eq(ty, a, b) => {
                if let Some(ty) = ty {
                    f(ty, 0);
                }
                f(a, 0);
                f(b, 0);
            }
            Term::J(m, b, p, _) => {
                f(m, 0);
                f(b, 0);
                f(p, 0);
            }
            Term::Loc(_, t) | Term::Proj(_, _, t) => f(t, 0),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(ix: usize) -> Term {
        Term::Var(ix)
    }

    fn rc(t: Term) -> Rc<Term> {
        Rc::new(t)
    }

    fn lam(body: Term) -> Term {
        Term::Lam("x".into(), Icit::Explicit, rc(body), ProofMark::Unknown)
    }

    fn pi(dom: Term, cod: Term) -> Term {
        Term::Pi(
            "x".into(),
            Icit::Explicit,
            rc(dom),
            rc(cod),
            ProofMark::Unknown,
        )
    }

    /// A million nested applications drop on a stack far too small to
    /// recurse through them.
    #[test]
    fn freeing_a_deep_term_does_not_overflow_the_stack() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut term = Term::Refl;
                for _ in 0..1_000_000 {
                    term = Term::app(term, v(0));
                }
                drop(term);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    fn data(args: Vec<Term>) -> Term {
        Term::data(DataId(0), args)
    }

    fn case(ix: usize, names: usize, body: Term) -> Term {
        Term::Case(
            ix,
            DataId(0),
            vec![Branch {
                names: (0..names).map(|_| "y".into()).collect(),
                body: Some(Rc::new(body)),
            }]
            .into(),
        )
    }

    impl Term {
        fn shifted(&self, by: usize, cutoff: usize) -> Term {
            let g = crate::globals::Kernel::default();
            let _operation = g.machine.budget.start(crate::budget::Limits::default());
            self.shift(&g.ev(), by, cutoff).unwrap()
        }
    }

    fn dropped(t: &Term, keep: usize, drop: usize) -> Option<Term> {
        let g = crate::globals::Kernel::default();
        let _operation = g.machine.budget.start(crate::budget::Limits::default());
        t.drop_vars(&g.ev(), keep, drop).unwrap()
    }

    #[test]
    fn drop_vars_lowers_when_no_removed_variable_occurs() {
        // keep 1, drop 2: variable 0 stays, 1 and 2 go, 3 becomes 1.
        let t = Term::app(v(0), v(3));
        assert_same(dropped(&t, 1, 2).unwrap(), Term::app(v(0), v(1)));
        // Under a binder the removed range moves with it.
        assert_same(dropped(&lam(v(4)), 1, 2).unwrap(), lam(v(2)));
    }

    #[test]
    fn drop_vars_refuses_a_removed_variable_that_occurs() {
        assert!(dropped(&v(1), 1, 2).is_none());
        assert!(dropped(&v(2), 1, 2).is_none());
        assert!(dropped(&lam(v(2)), 1, 1).is_none(), "under a binder");
        assert!(
            dropped(&case(1, 0, Term::Refl), 1, 1).is_none(),
            "scrutinee"
        );
    }

    #[test]
    fn drop_vars_allows_a_removed_variable_in_an_unknowns_arguments() {
        let t = Term::app(Term::app(Term::Meta(0), v(1)), v(0));
        let expected = Term::app(Term::app(Term::Meta(0), v(0)), v(0));
        assert_same(dropped(&t, 1, 1).unwrap(), expected);
    }

    /// Compares terms by their debug output (binder names are all the same here).
    fn assert_same(actual: Term, expected: Term) {
        assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
    }

    #[test]
    fn instantiating_a_body_with_a_variable_renumbers_around_it() {
        let g = crate::globals::Kernel::default();
        let _operation = g.machine.budget.start(crate::budget::Limits::default());
        // Body `v0 v1 (y => v0 v1 v2)` applied to outer v3: the bound v0
        // becomes v3, free v1 becomes v0; under y, v1 is that same bound
        // variable (now v4), v2 is the old v1 (now v1), v0 is y.
        let body = Term::app(
            Term::app(v(0), v(1)),
            Term::Lam(
                "y".into(),
                Icit::Explicit,
                rc(Term::app(Term::app(v(0), v(1)), v(2))),
                ProofMark::Unknown,
            ),
        );
        let expected = Term::app(
            Term::app(v(3), v(0)),
            Term::Lam(
                "y".into(),
                Icit::Explicit,
                rc(Term::app(Term::app(v(0), v(4)), v(1))),
                ProofMark::Unknown,
            ),
        );
        assert_same(body.instantiate_var(&g.ev(), 3).unwrap(), expected);
        // A case on the bound variable scrutinises the new one.
        assert_same(
            case(0, 1, v(1)).instantiate_var(&g.ev(), 2).unwrap(),
            case(2, 1, v(3)),
        );
    }

    #[test]
    fn beta_normal_reduces_lambda_applications_only() {
        let g = crate::globals::Kernel::default();
        let _operation = g.machine.budget.start(crate::budget::Limits::default());
        assert_same(
            Term::app(lam(v(0)), Term::Refl)
                .beta_normal(&g.ev())
                .unwrap(),
            Term::Refl,
        );
        assert_same(
            Term::app(lam(Term::app(Term::Def(DefId(0)), v(0))), Term::Refl)
                .beta_normal(&g.ev())
                .unwrap(),
            Term::app(Term::Def(DefId(0)), Term::Refl),
        );
        assert_same(
            Term::Def(DefId(0)).beta_normal(&g.ev()).unwrap(),
            Term::Def(DefId(0)),
        );
        // Under a binder, and an annotated lambda's head.
        assert_same(
            lam(Term::app(lam(v(0)), v(0)))
                .beta_normal(&g.ev())
                .unwrap(),
            lam(v(0)),
        );
        assert_same(
            Term::app(Term::Ann(rc(lam(v(0))), rc(Term::Sort(Sort::Prop))), v(1))
                .beta_normal(&g.ev())
                .unwrap(),
            v(1),
        );
        // The substitution can make a new redex: (x => x a) (y => y) is a.
        assert_same(
            Term::app(lam(Term::app(v(0), v(1))), lam(v(0)))
                .beta_normal(&g.ev())
                .unwrap(),
            v(0),
        );
        // A match on the bound variable needs a variable: the redex stays.
        let matches_on_the_argument = Term::app(
            lam(case(0, 1, Term::Refl)),
            Term::Proj(DataId(0), 0, rc(v(0))),
        );
        assert_same(
            matches_on_the_argument
                .clone()
                .beta_normal(&g.ev())
                .unwrap(),
            matches_on_the_argument,
        );
    }

    #[test]
    fn shift_moves_only_free_variables() {
        // x => x y, with y free: y moves, x doesn't.
        assert_same(
            lam(Term::app(v(0), v(1))).shifted(2, 0),
            lam(Term::app(v(0), v(3))),
        );
        // Below the cutoff, nothing moves.
        assert_same(Term::app(v(0), v(1)).shifted(5, 1), Term::app(v(0), v(6)));
    }

    #[test]
    fn shift_goes_under_every_binder_and_into_every_child() {
        // In (x : v0) -> v0 v1, the domain's v0 is free, the codomain's v0 is x.
        assert_same(
            pi(v(0), Term::app(v(0), v(1))).shifted(1, 0),
            pi(v(1), Term::app(v(0), v(2))),
        );
        // A case binds its fields in its branches, and its scrutinee can move.
        assert_same(
            case(1, 2, Term::app(v(1), v(2))).shifted(1, 0),
            case(2, 2, Term::app(v(1), v(3))),
        );
        assert_same(case(0, 1, v(0)).shifted(1, 1), case(0, 1, v(0)));
        assert_same(
            Term::Eq(Some(rc(v(0))), rc(v(1)), rc(v(2))).shifted(1, 0),
            Term::Eq(Some(rc(v(1))), rc(v(2)), rc(v(3))),
        );
        assert_same(
            Term::J(rc(v(0)), rc(v(1)), rc(v(2)), ProofMark::Unknown).shifted(1, 1),
            Term::J(rc(v(0)), rc(v(2)), rc(v(3)), ProofMark::Unknown),
        );
        // Every argument of a quotient form, the implicit ones included.
        assert_same(
            Term::quot(QuotForm::Lift, vec![v(0), v(1), v(2), v(3), v(4), v(5)]).shifted(2, 3),
            Term::quot(QuotForm::Lift, vec![v(0), v(1), v(2), v(5), v(6), v(7)]),
        );
        assert_same(
            Term::Quot(
                QuotForm::Mk,
                vec![rc(v(0)), rc(v(1)), rc(v(2))],
                true,
                ProofMark::Unknown,
            )
            .shifted(1, 0),
            Term::Quot(
                QuotForm::Mk,
                vec![rc(v(1)), rc(v(2)), rc(v(3))],
                true,
                ProofMark::Unknown,
            ),
        );
        assert_same(
            Term::Ann(
                rc(data(vec![v(0)])),
                rc(Term::ctor(DataId(0), 0, vec![v(1)])),
            )
            .shifted(3, 0),
            Term::Ann(
                rc(data(vec![v(3)])),
                rc(Term::ctor(DataId(0), 0, vec![v(4)])),
            ),
        );
    }

    #[test]
    fn mentions_finds_free_occurrences_only() {
        assert!(v(0).mentions(0));
        assert!(!v(1).mentions(0));
        assert!(lam(v(1)).mentions(0));
        assert!(!lam(v(0)).mentions(0), "bound by the lambda");
        assert!(
            pi(v(0), Term::Sort(Sort::Prop)).mentions(0),
            "free in the domain"
        );
        assert!(
            !pi(Term::Sort(Sort::Prop), v(0)).mentions(0),
            "bound in the codomain"
        );
        assert!(pi(Term::Sort(Sort::Prop), v(1)).mentions(0));
        assert!(Term::app(Term::Refl, v(0)).mentions(0));
        assert!(Term::app(v(0), Term::Refl).mentions(0));
        assert!(data(vec![Term::Refl, v(0)]).mentions(0));
        assert!(case(0, 1, Term::Refl).mentions(0), "the scrutinee");
        assert!(case(1, 2, v(2)).mentions(0), "under the branch's fields");
        assert!(!case(1, 2, v(1)).mentions(0), "a field, not the variable");
        assert!(Term::Eq(Some(rc(v(0))), rc(Term::Refl), rc(Term::Refl)).mentions(0));
        assert!(Term::Eq(None, rc(Term::Refl), rc(v(0))).mentions(0));
        assert!(Term::J(rc(Term::Refl), rc(Term::Refl), rc(v(0)), ProofMark::Unknown).mentions(0));
        assert!(Term::J(rc(Term::Refl), rc(v(0)), rc(Term::Refl), ProofMark::Unknown).mentions(0));
        assert!(Term::Ann(rc(Term::Refl), rc(v(0))).mentions(0));
        // In every argument of every quotient form: an occurrence only in
        // the relation counts (R13).
        for form in QuotForm::ALL {
            for i in 0..form.arity() {
                let args = (0..form.arity())
                    .map(|j| if j == i { v(0) } else { Term::Refl })
                    .collect();
                assert!(Term::quot(form, args).mentions(0), "{form:?} argument {i}");
            }
            let closed = (0..form.arity()).map(|_| Term::Refl).collect();
            assert!(!Term::quot(form, closed).mentions(0));
        }
        assert!(!lam(Term::quot(QuotForm::Type, vec![v(0), Term::Refl])).mentions(0));
        assert!(!Term::Meta(0).mentions(0));
    }
}
