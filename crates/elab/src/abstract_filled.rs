//! An abstract type's constructor that the checker put into a term
//! itself (SW-8038). `E-ABSTRACT` is raised where the source names a
//! constructor (`abstract_types.rs`); a term can come to hold one that
//! nothing written names, when an unknown is solved from a type that
//! shows it:
//!
//! ```text
//! theorem Pass.shown: Pass.use Token 0 = Pass.use Token 0   -- in the home
//! def grab [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass
//! def forged: Pass := grab Pass.shown                       -- outside: `pass` is `Token`
//! ```
//!
//! So every body is read once more as it goes to the kernel, whatever
//! made it (an implicit argument, a `_`, a pipe, a `let`): outside the
//! home, a constructor of the type where a running program would compute
//! it is `E-ABSTRACT`. Where nothing runs (a proof, a type, an argument or
//! a field that is erased) it stays, as a lemma's statement may fix a
//! `Bag` in a proof. What the home's own definitions build is behind their
//! names, so a call of one, an instance or a field's default never shows
//! here.
//!
//! Where a part of a body runs is read off the kernel's records, with no
//! type inferred: a definition's parameters from its checked type (a
//! proof by the binder's mark or its written type, a type by its domain),
//! a constructor's fields from
//! [`stitchwort_core::globals::Ctor::field_erased`], a `let` from its
//! written type, a `J` and a quotient form from their marks. The body
//! isn't marked yet (the kernel marks it), so a lambda's variable is known
//! only when its function type is at hand, and an application whose head
//! isn't known to be a proof or a type is taken to run: the safe side,
//! which refuses.
//!
//! An argument that is data runs only if the function called runs its
//! parameter ([`Reader::parameter_runs`]): a value of a type stated with a
//! constructor, `aTag: Tagged Token`, passes `Token` to every function
//! taking a `Tagged pass`, to the field's accessor `Tagged.n [pass]`
//! first, and a function that only passes it on to such functions, or
//! never names it where it runs, can't give it to the program. One that
//! returns it, stores it or matches on it can (`grab` above), and so can
//! one whose body isn't here to read.

use std::cell::RefCell;
use std::rc::Rc;

use stitchwort_core::collections::HashMap;
use stitchwort_core::{DataId, DefId, Icit, Kernel, QuotForm, Sort, Term};
use stitchwort_syntax::Span;

use crate::abstract_types::{Filled, Use, abstract_diagnostic, under};
use crate::check::Result;
use crate::state::Tables;

/// A constructor of an abstract type where a term outside its home runs.
struct Built {
    data: DataId,
    constructor: usize,
    /// The nearest source location around it.
    span: Option<Span>,
    /// The definition and the parameter it is the whole argument for.
    argument: Option<(DefId, usize)>,
}

/// Whether a part of a term is computed when the program runs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lands {
    Runs,
    /// A proof or a type, or inside one.
    Erased,
}

/// The variables in scope, innermost first.
struct Bind {
    lands: Lands,
    up: Scope,
}

type Scope = Option<Rc<Bind>>;

fn bind(up: &Scope, lands: Lands) -> Scope {
    Some(Rc::new(Bind {
        lands,
        up: up.clone(),
    }))
}

/// Where the variable with de Bruijn index `index` lands; one from outside
/// the term read runs.
fn lookup(scope: &Scope, index: usize) -> Lands {
    let mut at = scope;
    for _ in 0..index {
        match at {
            Some(b) => at = &b.up,
            None => return Lands::Runs,
        }
    }
    at.as_ref().map_or(Lands::Runs, |b| b.lands)
}

/// Whether `ty`, as written, is a proposition: after its arrows an
/// equation, a data type in `Prop`, or a call of a definition whose type
/// ends in `Prop`. `false` when that can't be read off it.
fn states_prop(g: &Kernel, ty: &Term) -> bool {
    let mut t = ty.strip_loc();
    while let Term::Pi(_, _, _, cod, _) = t {
        t = cod.strip_loc();
    }
    match t {
        Term::Eq(..) => true,
        Term::Data(d, _) => g.data(*d).sort() == Sort::Prop,
        _ => match t.spine().0 {
            Term::Def(id) => {
                let mut result = g.def(*id).ty().strip_loc();
                while let Term::Pi(_, _, _, cod, _) = result {
                    result = cod.strip_loc();
                }
                matches!(result, Term::Sort(Sort::Prop))
            }
            _ => false,
        },
    }
}

/// Where a variable of a binder with domain `dom` lands, `proof` saying
/// whether the binder is marked as a proof's: as a parameter's erasure is
/// decided, a proof or a type former is erased.
fn binder(g: &Kernel, dom: &Term, proof: bool) -> Lands {
    if proof || dom.is_type_former_type() || states_prop(g, dom) {
        Lands::Erased
    } else {
        Lands::Runs
    }
}

/// A part of the term still to read, which runs.
struct Part<'a> {
    term: &'a Term,
    scope: Scope,
    /// How many variables are in scope.
    depth: usize,
    /// The part's type as far as it is at hand, for its lambdas' binders.
    /// Read only for its shape and marks, so it may be under fewer binders
    /// than the part.
    ty: Option<&'a Term>,
    span: Option<Span>,
    argument: Option<(DefId, usize)>,
}

/// What a reading looks for where the term runs.
#[derive(Clone, Copy)]
enum Seek {
    /// A constructor of an abstract type whose home is outside.
    Built,
    /// The variable bound at this level (the term's outermost is 0).
    Variable(usize),
}

/// What a reading found.
enum Found {
    Built(Built),
    Variable,
}

/// Reads terms of the declaration keyed `here` for what runs in them.
struct Reader<'a> {
    g: &'a Kernel,
    homes: &'a HashMap<DataId, String>,
    here: &'a str,
    /// [`Reader::parameter_runs`]' answers so far; `false` too for one
    /// being worked out, so that a parameter a recursive function only
    /// passes to itself doesn't run.
    parameters: RefCell<HashMap<(DefId, usize), bool>>,
}

impl<'a> Reader<'a> {
    fn outside(&self, d: DataId) -> bool {
        (self.homes.get(&d)).is_some_and(|home| !under(self.here, home))
    }

    /// Whether `term` holds what `seek` looks for anywhere, `depth`
    /// variables in scope: if not, no part of it need be read.
    fn holds(&self, term: &Term, depth: usize, seek: Seek) -> bool {
        match seek {
            Seek::Built => term
                .subterms()
                .any(|(t, _)| matches!(t, Term::Ctor(d, ..) if self.outside(*d))),
            Seek::Variable(level) => depth > level && term.mentions(depth - 1 - level),
        }
    }

    /// Whether definition `id` runs its parameter `i`: its body names the
    /// parameter where it runs, other than as an argument for a parameter
    /// that itself doesn't run. `true` for one whose body can't be read: a
    /// definition with none yet (one being defined, a native), or whose
    /// body has fewer lambdas than that.
    fn parameter_runs(&self, id: DefId, i: usize) -> bool {
        if let Some(&known) = self.parameters.borrow().get(&(id, i)) {
            return known;
        }
        self.parameters.borrow_mut().insert((id, i), false);
        let def = self.g.def(id);
        let runs = match def.body() {
            Some(body) if body.count_lams() > i => {
                self.first(body, def.ty(), Seek::Variable(i)).is_some()
            }
            _ => true,
        };
        self.parameters.borrow_mut().insert((id, i), runs);
        runs
    }

    /// The first thing `seek` looks for in a part of `term` that runs.
    /// `term` is a body of type `ty`, which runs as a whole.
    fn first(&self, term: &'a Term, ty: &'a Term, seek: Seek) -> Option<Found> {
        let g = self.g;
        // Most bodies hold none anywhere: one pass that looks at nothing else.
        if matches!(seek, Seek::Built) && !self.holds(term, 0, seek) {
            return None;
        }
        // A work list, not recursion: a long list literal is a long chain of
        // constructors.
        let mut pending = vec![Part {
            term,
            scope: None,
            depth: 0,
            ty: Some(ty),
            span: None,
            argument: None,
        }];
        while let Some(part) = pending.pop() {
            let Part {
                mut term,
                scope,
                depth,
                ty,
                mut span,
                argument,
            } = part;
            loop {
                match term {
                    Term::Loc(at, inner) => {
                        if *at != Span::NOWHERE {
                            span = Some(*at);
                        }
                        term = inner;
                    }
                    Term::Ann(inner, _) => term = inner,
                    _ => break,
                }
            }
            // A part of this one that runs, in the same scope.
            let sub = |term: &'a Term| Part {
                term,
                scope: scope.clone(),
                depth,
                ty: None,
                span,
                argument: None,
            };
            let sought = |index: usize| match seek {
                Seek::Variable(level) => depth > level && index == depth - 1 - level,
                Seek::Built => false,
            };
            match term {
                // Nothing in a type runs.
                Term::Data(..) | Term::Pi(..) | Term::Eq(..) | Term::Sort(_) => {}
                Term::Var(index) => {
                    if sought(*index) {
                        return Some(Found::Variable);
                    }
                }
                Term::Def(_)
                | Term::Nat(_)
                | Term::Chars(_)
                | Term::Refl
                | Term::Meta(_)
                | Term::Loc(..)
                | Term::Ann(..) => {}
                Term::Lam(_, _, body, mark) => {
                    let (variable, rest) = match ty.map(Term::strip_loc) {
                        Some(Term::Pi(_, _, dom, cod, pi)) => (
                            binder(g, dom, pi.is_proof() || mark.is_proof()),
                            Some(&**cod),
                        ),
                        _ if mark.is_proof() => (Lands::Erased, None),
                        _ => (Lands::Runs, None),
                    };
                    pending.push(Part {
                        scope: bind(&scope, variable),
                        depth: depth + 1,
                        ty: rest,
                        ..sub(body)
                    });
                }
                Term::Let(_, of, value, body, _, mark) => {
                    let variable = binder(g, of, mark.is_proof());
                    if variable == Lands::Runs {
                        pending.push(Part {
                            ty: Some(of),
                            ..sub(value)
                        });
                    }
                    pending.push(Part {
                        scope: bind(&scope, variable),
                        depth: depth + 1,
                        ty,
                        ..sub(body)
                    });
                }
                Term::Ctor(d, c, fields) => {
                    let data = g.data(*d);
                    // A proof, whatever it holds: `Witness token proof`.
                    if data.sort() == Sort::Prop {
                        continue;
                    }
                    if matches!(seek, Seek::Built) && self.outside(*d) {
                        return Some(Found::Built(Built {
                            data: *d,
                            constructor: *c,
                            span,
                            argument,
                        }));
                    }
                    let erased = data.ctors().get(*c).map(|ctor| &ctor.field_erased);
                    for (i, field) in fields.iter().enumerate() {
                        if erased.and_then(|e| e.get(i)) != Some(&true) {
                            pending.push(sub(field));
                        }
                    }
                }
                Term::Proj(_, _, of) => pending.push(sub(of)),
                Term::Case(index, d, branches) => {
                    if sought(*index) {
                        return Some(Found::Variable);
                    }
                    let data = g.data(*d);
                    for (c, branch) in branches.iter().enumerate() {
                        let Some(body) = &branch.body else { continue };
                        let erased = data.ctors().get(c).map(|ctor| &ctor.field_erased);
                        let mut inner = scope.clone();
                        for i in 0..branch.names.len() {
                            let field = match erased.and_then(|e| e.get(i)) {
                                Some(true) => Lands::Erased,
                                _ => Lands::Runs,
                            };
                            inner = bind(&inner, field);
                        }
                        pending.push(Part {
                            scope: inner,
                            depth: depth + branch.names.len(),
                            ty,
                            ..sub(body)
                        });
                    }
                }
                Term::NumCase(index, arms, default) => {
                    if sought(*index) {
                        return Some(Found::Variable);
                    }
                    let bodies = arms.iter().map(|arm| &arm.body).chain([default]);
                    pending.extend(bodies.map(|body| Part { ty, ..sub(body) }));
                }
                Term::J(_, base, _, mark) => {
                    if !mark.is_proof() {
                        pending.push(sub(base));
                    }
                }
                Term::Quot(form, args, erased, mark) => {
                    // `Quot.mk A r a` runs `a`; `Quot.lift A r B f h q` runs
                    // `f` and `q`.
                    let run: &[usize] = match form {
                        QuotForm::Mk if !*erased => &[2],
                        QuotForm::Lift if !mark.is_proof() => &[3, 5],
                        _ => &[],
                    };
                    pending.extend(run.iter().filter_map(|&i| args.get(i)).map(|a| sub(a)));
                }
                Term::App(..) => {
                    let (head, args) = term.spine();
                    match head {
                        Term::Def(id) => {
                            let def = g.def(*id);
                            if def.proof() || def.ty().is_type_former_type() {
                                continue;
                            }
                            let mut rest = Some(def.ty().strip_loc());
                            for (i, arg) in args.into_iter().enumerate() {
                                let (lands, of) = match rest {
                                    Some(Term::Pi(_, _, dom, cod, mark)) => {
                                        rest = Some(cod.strip_loc());
                                        (binder(g, dom, mark.is_proof()), Some(&**dom))
                                    }
                                    _ => {
                                        rest = None;
                                        (Lands::Runs, None)
                                    }
                                };
                                // The function's body is read only for an
                                // argument that holds what is looked for.
                                if lands == Lands::Runs
                                    && self.holds(arg, depth, seek)
                                    && self.parameter_runs(*id, i)
                                {
                                    pending.push(Part {
                                        ty: of,
                                        argument: Some((*id, i)),
                                        ..sub(arg)
                                    });
                                }
                            }
                        }
                        Term::Var(index) => {
                            if sought(*index) {
                                return Some(Found::Variable);
                            }
                            if lookup(&scope, *index) == Lands::Runs {
                                pending.extend(args.into_iter().map(sub));
                            }
                        }
                        _ => {
                            pending.push(sub(head));
                            pending.extend(args.into_iter().map(sub));
                        }
                    }
                }
            }
        }
        None
    }
}

/// `E-ABSTRACT` if a body of `members`, about to be defined, builds a
/// value of an abstract type from its representation outside the type's
/// home, where the program would compute it. No source does (naming a
/// constructor there is refused where it is resolved), so the checker
/// worked it out. A theorem's proof and a type's definition run nowhere.
pub(crate) fn refuse_built(g: &Kernel, tables: &Tables, members: &[(DefId, Term)]) -> Result<()> {
    let homes = tables.abstract_homes_all();
    if homes.is_empty() {
        return Ok(());
    }
    for (id, body) in members {
        let def = g.def(*id);
        if def.proof() || def.ty().is_type_former_type() {
            continue;
        }
        let reader = Reader {
            g,
            homes,
            here: def.path(),
            parameters: RefCell::default(),
        };
        if let Some(Found::Built(built)) = reader.first(body, def.ty(), Seek::Built) {
            return Err(refusal(g, tables, &built, def.path(), def.span()));
        }
    }
    Ok(())
}

/// [`refuse_built`] for `term`, an expression typed in the namespace
/// `here`, which no definition holds.
pub(crate) fn refuse_built_in(
    g: &Kernel,
    tables: &Tables,
    here: &str,
    term: &Term,
    span: Span,
) -> Result<()> {
    let homes = tables.abstract_homes_all();
    if homes.is_empty() {
        return Ok(());
    }
    let reader = Reader {
        g,
        homes,
        here,
        parameters: RefCell::default(),
    };
    // No type is at hand: one is read only for a lambda's binders, and
    // without it they are taken to run.
    match reader.first(term, &Term::Refl, Seek::Built) {
        Some(Found::Built(built)) => Err(refusal(g, tables, &built, here, span)),
        _ => Ok(()),
    }
}

/// `key` as the declaration keyed `here` would write it: without the
/// namespaces the two share.
fn written<'k>(key: &'k str, here: &str) -> &'k str {
    let key = crate::scope::display(key);
    let mut rest = key;
    for part in crate::scope::display(here).split('.') {
        match rest.strip_prefix(part).and_then(|r| r.strip_prefix('.')) {
            Some(after) => rest = after,
            None => break,
        }
    }
    rest
}

/// The error for `built` in the declaration keyed `here`, at its own place
/// or else at `around`.
fn refusal(
    g: &Kernel,
    tables: &Tables,
    built: &Built,
    here: &str,
    around: Span,
) -> stitchwort_syntax::Diagnostic {
    let data = g.data(built.data);
    let constructor = &data.ctors()[built.constructor];
    // A record's constructor has no name a program writes.
    let named = (!data.record()).then(|| crate::scope::display(&constructor.name));
    let parameter = built.argument.and_then(|(f, i)| {
        let def = g.def(f);
        let mut ty = def.ty().strip_loc();
        for _ in 0..i {
            match ty {
                Term::Pi(_, _, _, cod, _) => ty = cod.strip_loc(),
                _ => return None,
            }
        }
        match ty {
            Term::Pi(name, icit, ..) => Some((def, name, !matches!(icit, Icit::Explicit))),
            _ => None,
        }
    });
    let filled = Filled {
        constructor: named,
        argument: parameter
            .as_ref()
            .map(|(def, name, implicit)| (written(def.path(), here), &***name, *implicit)),
    };
    abstract_diagnostic(
        g,
        tables,
        built.data,
        built.span.unwrap_or(around),
        Use::Filled(filled),
        // A definition's key doesn't say whether the library declares it;
        // the library's own bodies are taken for a program's, which only
        // changes the last note's advice.
        false,
    )
}
