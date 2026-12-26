//! A canonical text of everything an elaborator holds that later code
//! reads, for the check cache's differential test
//! (docs/proposals/check-cache.md §5.4): a session loaded from the cache
//! must give the same text as one that elaborated everything.
//!
//! It is written independently of the entry encoding, so a field the
//! encoder forgets shows up as a difference: `state::Tables::dump` prints
//! each table whole through its kind, and each row's text is written here
//! ([`Dump`]), apart from its bytes (`rows.rs`). A session's load order is the
//! same with and without the cache, so ids are printed as they are, except
//! under [`by_path`], for answers compared across sessions.

use std::fmt::Write;

use stitchwort_core::globals::{FieldDefaults, ParamDefaults, UpdateShown};
use stitchwort_core::js_repr::JsRepr;
use stitchwort_core::{Ev, Icit, Term};
use stitchwort_syntax::Span;

use crate::Elaborator;
use crate::TestDecl;
use crate::effects::AbilityInfo;
use crate::interfaces::{InstanceInfo, InterfaceInfo};
use crate::lift::MatchColumns;
use crate::reading::{ReadingInfo, TestHead};
use crate::records::RecordInfo;
use crate::state::Dump;
use crate::state::paths::DeclPaths;
use std::rc::Rc;
use stitchwort_core::{DataId, DefId};

thread_local! {
    /// Set while [`by_path`] runs: declarations are written by path and
    /// positions left out.
    static PATHS: std::cell::RefCell<Option<DeclPaths>> = const { std::cell::RefCell::new(None) };
    /// Set while [`canonical_dump_by_name`] runs: positions are kept too.
    static POSITIONS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f` with every dump written the same in every session that holds
/// the same declarations, whatever order they were loaded in, for the read
/// lists' answers (`cache/shadow.rs`): each declaration by its path rather
/// than its load-order number, and positions left out (a reader's
/// diagnostic pointing at a row is the reader's own, cache-end-state.md
/// §4.3 row D). `paths` is synced with `env` first, and lent to the dump
/// meanwhile.
pub(crate) fn by_path<R>(
    paths: &std::cell::RefCell<DeclPaths>,
    env: &stitchwort_core::env::Env,
    f: impl FnOnce() -> R,
) -> R {
    if PATHS.with(|p| p.borrow().is_some()) {
        return f();
    }
    paths.borrow_mut().sync(env);
    PATHS.with(|p| *p.borrow_mut() = Some(std::mem::take(&mut *paths.borrow_mut())));
    // Lent back even if `f` unwinds.
    struct Back<'p>(&'p std::cell::RefCell<DeclPaths>);
    impl Drop for Back<'_> {
        fn drop(&mut self) {
            if let Some(lent) = PATHS.with(|p| p.borrow_mut().take()) {
                *self.0.borrow_mut() = lent;
            }
        }
    }
    let _back = Back(paths);
    f()
}

fn by_path_on() -> bool {
    PATHS.with(|p| p.borrow().is_some())
}

/// The definitions `ids`: their numbers, or under [`by_path`] their paths,
/// in the paths' order.
fn def_refs(ids: impl IntoIterator<Item = usize>) -> String {
    if !by_path_on() {
        return format!("{:?}", ids.into_iter().collect::<Vec<_>>());
    }
    let mut paths: Vec<String> = ids.into_iter().map(|id| def_ref(DefId(id))).collect();
    paths.sort();
    format!("{paths:?}")
}

/// Definition `id`: its number, or under [`by_path`] its path.
fn def_ref(id: DefId) -> String {
    PATHS.with(
        |p| match p.borrow().as_ref().and_then(|p| p.def_path(id.0)) {
            Some(path) => path.to_string(),
            None => id.0.to_string(),
        },
    )
}

/// Data type `id`, as [`def_ref`].
fn data_ref(id: DataId) -> String {
    PATHS.with(
        |p| match p.borrow().as_ref().and_then(|p| p.data_path(id.0)) {
            Some(path) => path.to_string(),
            None => id.0.to_string(),
        },
    )
}

/// `text`, a `Debug` print, with each `DefId(n)` and `DataId(n)` in it
/// written as [`def_ref`] and [`data_ref`] write them.
fn debug_ids(text: String) -> String {
    if !by_path_on() {
        return text;
    }
    let mut out = String::with_capacity(text.len());
    let mut rest = text.as_str();
    while let Some(at) = rest.find("Id(") {
        let (kind, start) = if rest[..at].ends_with("Def") {
            (Some(true), at - 3)
        } else if rest[..at].ends_with("Data") {
            (Some(false), at - 4)
        } else {
            (None, at)
        };
        let digits = &rest[at + 3..];
        let n_len = digits
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(digits.len());
        match (
            kind,
            digits[..n_len].parse::<usize>(),
            digits[n_len..].starts_with(')'),
        ) {
            (Some(def), Ok(n), true) => {
                out.push_str(&rest[..start]);
                out.push_str(&if def {
                    def_ref(DefId(n))
                } else {
                    data_ref(DataId(n))
                });
                rest = &digits[n_len + 1..];
            }
            _ => {
                out.push_str(&rest[..at + 3]);
                rest = &rest[at + 3..];
            }
        }
    }
    out.push_str(rest);
    out
}

fn span(out: &mut String, s: Span) {
    if by_path_on() && !POSITIONS.get() {
        return;
    }
    let _ = write!(out, "@{}:{}-{}", s.file.index(), s.start, s.end);
}

fn icit(i: Icit) -> &'static str {
    match i {
        Icit::Explicit => "e",
        Icit::Implicit => "i",
        Icit::Auto => "a",
    }
}

/// Every node of `t`, names, spans and flags included, without recursing.
/// A test's probe, as text.
fn dump_probe(out: &mut String, p: &crate::Probe) {
    let _ = write!(out, "(whole {} ", p.whole);
    if let Some(truth) = &p.truth {
        out.push_str("truth ");
        term(out, truth);
        out.push(' ');
    }
    match &p.kind {
        crate::ProbeKind::Other => out.push_str("other"),
        crate::ProbeKind::Compare { op, left, right } => {
            let _ = write!(out, "compare {op} ");
            term(out, left);
            out.push(' ');
            term(out, right);
        }
        crate::ProbeKind::And(a, b) => {
            out.push_str("and ");
            dump_probe(out, a);
            out.push(' ');
            dump_probe(out, b);
        }
        crate::ProbeKind::Arms {
            term: t,
            marker,
            arms,
        } => {
            let _ = write!(out, "arms d{} ", data_ref(*marker));
            term(out, t);
            for (op, at) in arms {
                let _ = write!(out, " {op}");
                span(out, *at);
            }
        }
    }
    out.push(')');
}

fn term(out: &mut String, t: &Term) {
    enum Item<'t> {
        Term(&'t Term),
        Text(&'static str),
    }
    let mut stack = vec![Item::Term(t)];
    while let Some(item) = stack.pop() {
        let t = match item {
            Item::Text(s) => {
                out.push_str(s);
                continue;
            }
            Item::Term(t) => t,
        };
        let mut children: Vec<&Term> = Vec::new();
        match t {
            Term::Var(i) => {
                let _ = write!(out, "v{i}");
            }
            Term::Def(id) => {
                let _ = write!(out, "d{}", def_ref(*id));
            }
            Term::Data(d, args) => {
                let _ = write!(out, "(D{}", data_ref(*d));
                children.extend(args.iter().map(|a| &**a));
            }
            Term::Ctor(d, c, args) => {
                let _ = write!(out, "(C{}.{c}", data_ref(*d));
                children.extend(args.iter().map(|a| &**a));
            }
            Term::Nat(n) => {
                let _ = write!(out, "n{n}");
            }
            Term::Chars(c) => {
                let s: String = c.as_slice().iter().collect();
                let _ = write!(out, "{s:?}");
            }
            Term::Sort(s) => {
                let _ = write!(out, "{s:?}");
            }
            Term::Pi(x, i, a, b, _) => {
                let _ = write!(out, "(Pi {x} {}", icit(*i));
                children.extend([&**a, &**b]);
            }
            Term::Lam(x, i, b, _) => {
                let _ = write!(out, "(Lam {x} {}", icit(*i));
                children.push(b);
            }
            Term::App(f, a, i) => {
                let _ = write!(out, "(App {}", icit(*i));
                children.extend([&**f, &**a]);
            }
            Term::Ann(a, b) => {
                out.push_str("(Ann");
                children.extend([&**a, &**b]);
            }
            Term::Let(x, ty, v, b, erased, _) => {
                let _ = write!(out, "(Let {x} {erased}");
                children.extend([&**ty, &**v, &**b]);
            }
            Term::Case(x, d, branches) => {
                let _ = write!(out, "(Case v{x} D{}", data_ref(*d));
                for b in branches.iter() {
                    let _ = write!(out, " [{}]", b.names.join(" "));
                    match &b.body {
                        Some(body) => children.push(body),
                        None => out.push_str(" impossible"),
                    }
                }
            }
            Term::NumCase(x, arms, default) => {
                let _ = write!(out, "(NumCase v{x}");
                for arm in arms.iter() {
                    let _ = write!(out, " {}", arm.value);
                    children.push(&arm.body);
                }
                children.push(default);
            }
            Term::Eq(ty, a, b) => {
                let _ = write!(out, "(Eq {}", ty.is_some());
                if let Some(ty) = ty {
                    children.push(ty);
                }
                children.extend([&**a, &**b]);
            }
            Term::Refl => out.push_str("refl"),
            Term::J(m, b, p, _) => {
                out.push_str("(J");
                children.extend([&**m, &**b, &**p]);
            }
            Term::Proj(d, i, t) => {
                let _ = write!(out, "(Proj D{}.{i}", data_ref(*d));
                children.push(t);
            }
            Term::Quot(form, args, erased, _) => {
                let _ = write!(out, "({} {erased}", form.name());
                children.extend(args.iter().map(|a| &**a));
            }
            Term::Loc(s, b) => {
                out.push_str("(Loc ");
                span(out, *s);
                children.push(b);
            }
            Term::Meta(m) => {
                let _ = write!(out, "?{m}");
            }
        }
        let opened = matches!(
            t,
            Term::Data(..)
                | Term::Ctor(..)
                | Term::Pi(..)
                | Term::Lam(..)
                | Term::App(..)
                | Term::Ann(..)
                | Term::Let(..)
                | Term::Case(..)
                | Term::NumCase(..)
                | Term::Eq(..)
                | Term::J(..)
                | Term::Proj(..)
                | Term::Quot(..)
                | Term::Loc(..)
        );
        if opened {
            stack.push(Item::Text(")"));
        }
        for c in children.into_iter().rev() {
            stack.push(Item::Term(c));
            stack.push(Item::Text(" "));
        }
    }
}

/// The canonical dump of `e` (see the module's comment).
pub fn canonical_dump(e: &Elaborator) -> String {
    dump(e, true)
}

/// [`canonical_dump`] without what a session loaded without proofs lacks
/// of a theorem (parallel-checking.md §10.4): the body, group, `unfolding`
/// list, transparency set and admission flags, and whether it is stated, are
/// printed `-` for a theorem that is stated, or that a load without proofs
/// would state (`stated_on_load`: the same set in both sessions). Every
/// other theorem prints in full, so a whole-loaded one that lost its
/// `unfolding` list, say, shows. A session loaded without proofs must give
/// the same text as one loaded whole.
pub fn canonical_dump_without_proofs(e: &Elaborator) -> String {
    dump(e, false)
}

/// [`canonical_dump`] with every declaration named by its path, not its
/// number, and the rows sorted: the same text for two sessions that hold
/// the same, in whatever order they made it. For comparing a session that
/// makes a time function when a declaration names it with one that makes it
/// before replaying an entry that depends on it (`make_time_dependencies`).
///
/// Left out, being only numbers: how many declarations came before a data
/// type, before the program and in each namespace.
pub fn canonical_dump_by_name(e: &Elaborator) -> String {
    struct Off;
    impl Drop for Off {
        fn drop(&mut self) {
            POSITIONS.set(false);
        }
    }
    POSITIONS.set(true);
    let _off = Off;
    let text = by_path(&e.session.paths, &e.kernel.env, || dump(e, true));
    // A row starts at a line's start; the rest of it is indented.
    let mut rows: Vec<String> = Vec::new();
    for line in text.lines() {
        match rows.last_mut() {
            Some(row) if line.starts_with(' ') => {
                row.push('\n');
                row.push_str(line);
            }
            // `namespace A 51..60`, `prelude_defs 700`.
            _ if line.starts_with("namespace ") => {
                let words: Vec<&str> = line.splitn(3, ' ').take(2).collect();
                rows.push(words.join(" "));
            }
            _ if line.starts_with("prelude_defs ") => {}
            _ => rows.push(line.to_string()),
        }
    }
    rows.sort();
    rows.join("\n") + "\n"
}

/// `text`, rows of the kernel's bindings (`builtin Nat = data 3`) and
/// `Debug` prints, with each declaration named as [`def_ref`] and
/// [`data_ref`] name it.
fn named(text: String) -> String {
    if !by_path_on() {
        return text;
    }
    let mut out = String::with_capacity(text.len());
    for line in debug_ids(text).lines() {
        let named = line.rsplit_once(" = ").and_then(|(what, bound)| {
            let (kind, rest) = bound.split_once(' ')?;
            let (id, rest) = rest.split_once(' ').unwrap_or((rest, ""));
            let id: usize = id.parse().ok()?;
            let path = match kind {
                "def" => def_ref(DefId(id)),
                "data" | "ctor" => data_ref(DataId(id)),
                _ => return None,
            };
            Some(format!("{what} = {kind} {path} {rest}"))
        });
        out.push_str(named.as_deref().unwrap_or(line));
        out.push('\n');
    }
    out
}

fn dump(e: &Elaborator, proofs: bool) -> String {
    let mut out = String::new();
    let g = &e.ev();
    declarations(g, &mut out, proofs);
    // Every binding, with every field of `Builtins`: a replay that skips,
    // repeats or leaves behind a native or Float registration shows here.
    let mut bound = String::new();
    g.env.registry().dump(&mut bound);
    g.env.builtins().dump(&mut bound);
    out.push_str(&named(bound));

    let mut scope = String::new();
    e.scope.dump(&mut scope);
    out.push_str(&named(scope));

    e.tables.dump(&mut out);
    let _ = writeln!(out, "module {:?}", e.unit.module_path);
    let _ = writeln!(out, "library {:?}", e.loaded_library_files());
    // What navigation recorded, which its index is made from.
    let mut nav = String::new();
    e.present
        .dump(&mut nav, &|key| e.scope.get(key).map(|(g, _)| g));
    out.push_str(&named(nav));
    out
}

/// The kernel's definitions and data types, as the canonical dump prints
/// them; without `proofs`, a theorem's proof and what comes of it as `-`.
pub(super) fn declarations(g: &Ev, out: &mut String, proofs: bool) {
    let statable = if proofs {
        Default::default()
    } else {
        super::stated_on_load(g, 0)
    };
    for (i, def) in g.env.defs().iter().enumerate() {
        // What a stated theorem doesn't have: hidden for each theorem a
        // load without proofs states (or would), so the text doesn't say
        // which were loaded how.
        let hide = !proofs
            && def.theorem()
            && (def.stated() || statable.contains(&stitchwort_core::DefId(i)));
        let shown = |text: String| if hide { "-".to_string() } else { text };
        let _ = write!(
            out,
            "def {} {} {} {:?} arity {} group {} theorem {} stated {} instance {} fold {} export {} opaque {} tailrec {} unfolding {} ",
            def_ref(DefId(i)),
            def.name(),
            def.path(),
            def.state(),
            // A theorem's arity is the shape of its proof, which nothing
            // checking against it may read (rule 6), and a stated theorem
            // has none: its body, below, says it where there is one.
            if def.theorem() {
                "-".to_string()
            } else {
                def.arity().to_string()
            },
            shown(match def.group() {
                Some(m) => format!("Some({})", def_refs(m.iter().map(|d| d.0))),
                None => "None".to_string(),
            }),
            def.theorem(),
            shown(def.stated().to_string()),
            def.instance(),
            def.fold(),
            def.export(),
            def.opaque(),
            def.tailrec(),
            shown(def_refs(def.unfolding().iter().map(|d| d.0))),
        );
        span(out, def.span());
        out.push_str("\n  ty ");
        term(out, def.ty());
        out.push_str("\n  body ");
        match def.body() {
            Some(b) if !hide => term(out, b),
            _ => out.push('-'),
        }
        // What admission works out besides the body, so that a trusted
        // replay (stage 3) is compared with a full check on it too.
        let (transparent, lift_leaf, bare_lift_leaf, recursive) = def.admitted_metadata();
        let _ = write!(
            out,
            "\n  transparent {} lift_leaf {} bare_lift_leaf {} recursive {} param_default {}",
            shown(def_refs(transparent.iter().map(|d| d.0))),
            shown(lift_leaf.to_string()),
            shown(bare_lift_leaf.to_string()),
            shown(recursive.to_string()),
            def.param_default(),
        );
        if let Some(run) = def.own_run_body() {
            out.push_str("\n  run ");
            term(out, run);
        }
        for v in def.validators() {
            let _ = write!(out, "\n  validator {} ", v.param);
            term(out, &v.decision);
        }
        out.push('\n');
    }
    for (i, data) in g.env.datas().iter().enumerate() {
        let _ = write!(
            out,
            "data {} {} {} {:?} {:?} record {} eta {} no_eta {} auto {:?} proofs {:?} group [{}] before {} ",
            data_ref(DataId(i)),
            data.name(),
            data.path(),
            data.state(),
            data.sort(),
            data.record(),
            data.eta(),
            data.no_eta(),
            data.auto_params(),
            data.proof_params(),
            (data.group().iter().map(|d| data_ref(*d)))
                .collect::<Vec<_>>()
                .join(", "),
            if by_path_on() {
                "-".to_string()
            } else {
                format!("{} {}", data.defs_before(), data.datas_before())
            },
        );
        span(out, data.span());
        for (x, t) in data.params().iter() {
            let _ = write!(out, "\n  param {x} ");
            term(out, t);
        }
        for (x, t) in data.indices().iter() {
            let _ = write!(out, "\n  index {x} ");
            term(out, t);
        }
        for ctor in data.ctors() {
            let _ = write!(
                out,
                "\n  ctor {} sorts {:?} erased {:?} implicit {:?}{}",
                ctor.name,
                ctor.field_sorts,
                ctor.field_erased,
                ctor.implicit,
                if ctor.braced { " braced" } else { "" }
            );
            for (x, t) in &ctor.fields {
                let _ = write!(out, "\n    field {x} ");
                term(out, t);
            }
            for r in &ctor.result {
                out.push_str("\n    result ");
                term(out, r);
            }
        }
        for v in data.validators() {
            let _ = write!(out, "\n  validator {} {} ", v.ctor, v.field);
            term(out, &v.decision);
        }
        out.push('\n');
    }
}

impl Dump for DefId {
    fn dump(&self, out: &mut String) {
        out.push_str(&def_ref(*self));
    }
}

impl Dump for DataId {
    fn dump(&self, out: &mut String) {
        out.push_str(&data_ref(*self));
    }
}

impl Dump for Span {
    fn dump(&self, out: &mut String) {
        span(out, *self);
    }
}

impl Dump for String {
    fn dump(&self, out: &mut String) {
        out.push_str(self);
    }
}

impl<A: Dump, B: Dump> Dump for (A, B) {
    fn dump(&self, out: &mut String) {
        self.0.dump(out);
        out.push(' ');
        self.1.dump(out);
    }
}

impl<A: Dump, B: Dump, C: Dump> Dump for (A, B, C) {
    fn dump(&self, out: &mut String) {
        self.0.dump(out);
        out.push(' ');
        self.1.dump(out);
        out.push(' ');
        self.2.dump(out);
    }
}

impl Dump for RecordInfo {
    fn dump(&self, out: &mut String) {
        let projections: Vec<Option<String>> =
            self.projections.iter().map(|p| p.map(def_ref)).collect();
        let _ = write!(out, "{projections:?}");
    }
}

impl Dump for InterfaceInfo {
    fn dump(&self, out: &mut String) {
        let _ = write!(
            out,
            "{} supers {:?} projections {:?} methods {:?} relations {:?}",
            self.dict,
            self.supers
                .iter()
                .map(|(k, s)| (k, data_ref(*s)))
                .collect::<Vec<_>>(),
            self.projections
                .iter()
                .map(|p| def_ref(*p))
                .collect::<Vec<_>>(),
            self.methods.iter().map(|p| def_ref(*p)).collect::<Vec<_>>(),
            self.relations,
        );
    }
}

impl Dump for InstanceInfo {
    fn dump(&self, out: &mut String) {
        let _ = write!(
            out,
            "def {} {} {} valid {} ",
            def_ref(self.def),
            self.name,
            debug_ids(format!("{:?}", self.params)),
            self.valid
        );
        if let Some(s) = self.supplier {
            let _ = write!(out, "supplied by {} ", def_ref(s));
        }
        span(out, self.span);
    }
}

impl Dump for () {
    fn dump(&self, _: &mut String) {}
}

impl Dump for Rc<FieldDefaults> {
    fn dump(&self, out: &mut String) {
        out.push_str(&debug_ids(format!("{:?}", **self)));
    }
}

impl Dump for Rc<ParamDefaults> {
    fn dump(&self, out: &mut String) {
        out.push_str(&debug_ids(format!("{:?}", **self)));
    }
}

impl Dump for Rc<UpdateShown> {
    fn dump(&self, out: &mut String) {
        let _ = write!(out, "{} ", self.params);
        term(out, &self.base);
        for (field, value) in &self.fields {
            let _ = write!(out, " {field} = ");
            term(out, value);
        }
    }
}

impl Dump for Rc<JsRepr> {
    fn dump(&self, out: &mut String) {
        out.push_str(&debug_ids(format!("{:?}", **self)));
    }
}

impl Dump for Rc<MatchColumns> {
    fn dump(&self, out: &mut String) {
        let _ = write!(out, "{:?} {:?}", self.cols, self.eqs);
    }
}

impl Dump for Rc<ReadingInfo> {
    fn dump(&self, out: &mut String) {
        let head = match self.head {
            TestHead::Def(f) => format!("def {}", def_ref(f)),
            TestHead::And => "and".to_string(),
            TestHead::Or => "or".to_string(),
        };
        let _ = write!(
            out,
            "{} {head} {:?} pure {:?}",
            self.polarity, self.slots, self.pure_rows
        );
    }
}

impl Dump for AbilityInfo {
    fn dump(&self, out: &mut String) {
        let _ = write!(
            out,
            "{} op_data {} res {} elim {} ops {:?} order {:?}",
            self.name,
            data_ref(self.op_data),
            def_ref(self.res),
            def_ref(self.elim),
            self.ops,
            self.order
        );
    }
}

impl Dump for TestDecl {
    fn dump(&self, out: &mut String) {
        let _ = write!(
            out,
            "{} {} {} def {} ",
            self.library,
            self.namespace,
            self.name,
            def_ref(self.def)
        );
        span(out, self.span);
        if let Some(probe) = &self.probe {
            out.push_str(" probe ");
            dump_probe(out, probe);
        }
        if let Some(name) = &self.unfinished {
            let _ = write!(out, " unfinished {name}");
        }
        for note in &self.hidden_imports {
            let _ = write!(out, " hidden {note:?}");
        }
    }
}

impl Dump for std::rc::Rc<crate::rewrite::RuleSet> {
    fn dump(&self, out: &mut String) {
        for (k, (rule, reverse)) in self.rules.iter().enumerate() {
            if k > 0 {
                out.push(' ');
            }
            if *reverse {
                out.push_str("<-");
            }
            rule.dump(out);
        }
    }
}
