//! Applies of function values by call site, classified by whether
//! specialisation on function arguments that capture variables (stage 1 of
//! docs/proposals/native-strategy-survey.md, SW-2135 widened) would make
//! them direct calls. A measurement for SW-6654
//! (docs/reviews/SW-6654-stage0-specialisable.md).
//!
//! Only with the cargo feature `apply-sites`; without it every hook is an
//! empty `#[inline(always)]` function and [`classify`] is never called.
//! With it, [`crate::code::compile`] classifies each [`crate::ir::Expr::Apply`] of the
//! optimised program (and notes each call's and closure's arguments), the
//! machine counts each `Apply`, `TailApply`, `Call`, `TailCall` and
//! `Closure` instruction it runs, and each call of its eval/apply entry
//! from the runtime itself (effect continuations, handler clauses, folds,
//! over-application) by the source line that called it. `stitchwort run
//! --machine` prints the counts to standard error at the end of a run when
//! `STITCHWORT_APPLY_SITES` is set. Native code runs the same bytecode, so
//! its program applies are the same.
//!
//! The classification is static. The head of an apply has an origin in its
//! body: a function or dictionary written there ([`Origin::Known`]), a
//! parameter of the global function or lambda whose body it is, a capture
//! of the lambda, a field of a value taken apart (which inherits the
//! value's origin, so a method read from a dictionary parameter is that
//! parameter), or the result of a call. A global's parameter is *known* if
//! every call of the global passes there a function or dictionary written
//! at the call, or a known parameter or capture of the caller (the greatest
//! fixpoint, so recursion passing it on keeps it known); a lambda's
//! capture likewise over the closures made of it. Those are the applies a
//! specialiser of Lean's scope makes direct.

#[cfg(feature = "apply-sites")]
mod enabled {
    use std::collections::BTreeMap;

    use std::sync::Mutex;
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    use stitchwort_core::collections::{HashMap, HashSet};

    use crate::ir::{Expr, GlobalKind, Program};

    /// What a specialiser would make of an apply site.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub enum Class {
        /// The head is a function written in the same body (or bound to one
        /// by a `let`): direct already, by inlining.
        KnownHere,
        /// A parameter (or a field of one) of a recursive global, known at
        /// every call.
        ParamKnownRecursive,
        /// The same, of a global that isn't recursive.
        ParamKnownOther,
        /// A capture of a lambda, known at every closure made of it.
        CapturedKnown,
        /// A parameter known at some calls but not all.
        ParamMixed,
        /// A parameter known at no call (passed from data, or the global is
        /// itself used as a function value).
        ParamUnknown,
        /// A capture not known at every closure.
        CapturedUnknown,
        /// A lambda's parameter.
        LambdaParam,
        /// Read from a data structure that isn't a parameter or capture.
        FromData,
        /// The result of a call, apply or branch.
        Result,
        /// Compiled from an expression the classifier didn't see.
        Unclassified,
    }

    impl Class {
        pub fn name(self) -> &'static str {
            match self {
                Class::KnownHere => "known in the same body",
                Class::ParamKnownRecursive => {
                    "parameter of a recursive global, known at every call"
                }
                Class::ParamKnownOther => {
                    "parameter of a non-recursive global, known at every call"
                }
                Class::CapturedKnown => "lambda capture, known at every closure",
                Class::ParamMixed => "parameter, known at some calls only",
                Class::ParamUnknown => "parameter, known at no call",
                Class::CapturedUnknown => "lambda capture, not always known",
                Class::LambdaParam => "lambda parameter",
                Class::FromData => "read from a data structure",
                Class::Result => "result of a call or branch",
                Class::Unclassified => "unclassified",
            }
        }

        /// Whether the widened specialiser would make it direct.
        pub fn specialisable(self) -> bool {
            matches!(
                self,
                Class::KnownHere
                    | Class::ParamKnownRecursive
                    | Class::ParamKnownOther
                    | Class::CapturedKnown
            )
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum BodyRef {
        Global(u32),
        Lambda(u32),
        Entry,
    }

    #[derive(Clone, Copy, Debug)]
    enum Origin {
        Known,
        Param(u32),
        Captured(u32),
        LambdaParam,
        Data,
        Result,
    }

    /// What one use of a global passes a parameter: the passing body and
    /// the argument's origin, or `None` for a use as a function value.
    type Passed = Option<(BodyRef, Origin)>;

    /// A table of an image: each code's first instruction's index, and a
    /// count per instruction.
    type Counts = (Vec<usize>, Vec<AtomicU64>);

    #[derive(Default)]
    struct Facts {
        /// Per (global, parameter): the origins of the arguments passed
        /// there, with the body passing them; `None` for a use that passes
        /// nothing known (a function value).
        param_sites: HashMap<(u32, u32), Vec<Passed>>,
        cap_sites: HashMap<(u32, u32), Vec<(BodyRef, Origin)>>,
        applies: Vec<(*const Expr, BodyRef, Origin)>,
        /// Calls with their callee and arguments' origins, by address.
        calls: Vec<(*const Expr, BodyRef, u32, Vec<Origin>)>,
        /// Closures made, with their captures' origins, by address.
        closures: Vec<(*const Expr, BodyRef, u32, Vec<Origin>)>,
        /// Calls (edges for recursion), from the body's owning global.
        edges: Vec<(BodyRef, u32)>,
        /// Lambdas made in each body.
        made: Vec<(BodyRef, u32)>,
        /// Every global a body names (called, partly applied or as a
        /// value), for what the entry reaches.
        names: Vec<(BodyRef, u32)>,
    }

    struct Walk<'p> {
        program: &'p Program,
        body: BodyRef,
        params: u32,
        env: HashMap<u32, Origin>,
        facts: &'p mut Facts,
    }

    impl Walk<'_> {
        fn origin(&self, e: &Expr) -> Origin {
            match e {
                Expr::Local(s) => match self.env.get(s) {
                    Some(o) => *o,
                    None if *s < self.params => match self.body {
                        BodyRef::Global(_) => Origin::Param(*s),
                        BodyRef::Lambda(_) => Origin::LambdaParam,
                        BodyRef::Entry => Origin::Data,
                    },
                    None => Origin::Data,
                },
                Expr::Captured(i) => Origin::Captured(*i),
                Expr::Global(_)
                | Expr::PartialApp(..)
                | Expr::Closure(..)
                | Expr::Ctor(..)
                | Expr::DoneK => Origin::Known,
                Expr::Let(_, _, b) => self.origin(b),
                _ => Origin::Result,
            }
        }

        fn expr(&mut self, e: &Expr) {
            match e {
                Expr::Local(_)
                | Expr::Captured(_)
                | Expr::Erased
                | Expr::Lit(_)
                | Expr::DoneK
                | Expr::Unreachable => {}
                Expr::Global(g) => {
                    self.facts.names.push((self.body, g.0));
                    if let GlobalKind::Function { params, .. } =
                        &self.program.globals[g.0 as usize].kind
                    {
                        for k in 0..*params {
                            self.facts
                                .param_sites
                                .entry((g.0, k))
                                .or_default()
                                .push(None);
                        }
                    }
                }
                Expr::Call(g, args) | Expr::PartialApp(g, args) => {
                    self.facts.edges.push((self.body, g.0));
                    self.facts.names.push((self.body, g.0));
                    if matches!(e, Expr::Call(..)) {
                        let origins = args.iter().map(|a| self.origin(a)).collect();
                        self.facts
                            .calls
                            .push((e as *const Expr, self.body, g.0, origins));
                    }
                    for (k, a) in args.iter().enumerate() {
                        let o = self.origin(a);
                        self.facts
                            .param_sites
                            .entry((g.0, k as u32))
                            .or_default()
                            .push(Some((self.body, o)));
                        self.expr(a);
                    }
                    if matches!(e, Expr::PartialApp(..)) {
                        let all = self.program.globals[g.0 as usize].kind.params();
                        for k in args.len() as u32..all {
                            self.facts
                                .param_sites
                                .entry((g.0, k))
                                .or_default()
                                .push(None);
                        }
                    }
                }
                Expr::Prim(_, args) | Expr::Ctor(_, _, args) => {
                    for a in args {
                        self.expr(a);
                    }
                }
                Expr::Apply(f, args) => {
                    let o = self.origin(f);
                    self.facts.applies.push((e as *const Expr, self.body, o));
                    self.expr(f);
                    for a in args {
                        self.expr(a);
                    }
                }
                Expr::Closure(l, caps) => {
                    self.facts.made.push((self.body, l.0));
                    let origins = caps.iter().map(|c| self.origin(c)).collect();
                    self.facts
                        .closures
                        .push((e as *const Expr, self.body, l.0, origins));
                    for (i, c) in caps.iter().enumerate() {
                        let o = self.origin(c);
                        self.facts
                            .cap_sites
                            .entry((l.0, i as u32))
                            .or_default()
                            .push((self.body, o));
                        self.expr(c);
                    }
                }
                Expr::Let(s, v, b) => {
                    self.expr(v);
                    let o = self.origin(v);
                    let old = self.env.insert(*s, o);
                    self.expr(b);
                    restore(&mut self.env, *s, old);
                }
                Expr::Match(x, _, arms) => {
                    self.expr(x);
                    let o = match self.origin(x) {
                        Origin::Result | Origin::LambdaParam => Origin::Data,
                        o => o,
                    };
                    for arm in arms {
                        let olds: Vec<_> = arm
                            .fields
                            .iter()
                            .map(|(_, s)| (*s, self.env.insert(*s, o)))
                            .collect();
                        self.expr(&arm.body);
                        for (s, old) in olds.into_iter().rev() {
                            restore(&mut self.env, s, old);
                        }
                    }
                }
                Expr::NumSwitch(x, cases, d) => {
                    self.expr(x);
                    for (_, c) in cases {
                        self.expr(c);
                    }
                    self.expr(d);
                }
                Expr::If(c, t, f) => {
                    self.expr(c);
                    self.expr(t);
                    self.expr(f);
                }
            }
        }
    }

    fn restore(env: &mut HashMap<u32, Origin>, s: u32, old: Option<Origin>) {
        match old {
            Some(o) => {
                env.insert(s, o);
            }
            None => {
                env.remove(&s);
            }
        }
    }

    /// Each apply's class, by the address of its [`Expr::Apply`] node.
    pub fn classify(program: &Program) -> HashMap<usize, Site> {
        let mut facts = Facts::default();
        let walk = |body: BodyRef, params: u32, e: &Expr, facts: &mut Facts| {
            Walk {
                program,
                body,
                params,
                env: HashMap::default(),
                facts,
            }
            .expr(e);
        };
        for (g, global) in program.globals.iter().enumerate() {
            match &global.kind {
                GlobalKind::Function { params, body } => {
                    walk(BodyRef::Global(g as u32), *params, &body.expr, &mut facts)
                }
                GlobalKind::Constant { body } => {
                    walk(BodyRef::Global(g as u32), 0, &body.expr, &mut facts)
                }
                GlobalKind::Native(_) => {}
            }
        }
        for (l, lambda) in program.lambdas.iter().enumerate() {
            walk(
                BodyRef::Lambda(l as u32),
                lambda.params,
                &lambda.body.expr,
                &mut facts,
            );
        }
        walk(BodyRef::Entry, 0, &program.entry.expr, &mut facts);

        // Only bodies the entry reaches run: drop what the others pass (a
        // global inlined everywhere still has its body, with its closures).
        let mut next: HashMap<BodyRef, Vec<BodyRef>> = HashMap::default();
        for (b, g) in &facts.names {
            next.entry(*b).or_default().push(BodyRef::Global(*g));
        }
        for (b, l) in &facts.made {
            next.entry(*b).or_default().push(BodyRef::Lambda(*l));
        }
        // A reuse copy is named by no expression: the bytecode calls it in
        // place of its original, so it is reached, and passed to, as that is.
        let mut copy_of: HashMap<u32, u32> = HashMap::default();
        for (c, global) in program.globals.iter().enumerate() {
            if let crate::ir::Reuse::Copy { of, .. } | crate::ir::Reuse::Lends { of, .. } =
                global.reuse
            {
                copy_of.insert(c as u32, of.0);
                next.entry(BodyRef::Global(of.0))
                    .or_default()
                    .push(BodyRef::Global(c as u32));
            }
        }
        let mut live: HashSet<BodyRef> = HashSet::default();
        let mut stack = vec![BodyRef::Entry];
        while let Some(b) = stack.pop() {
            if live.insert(b) {
                stack.extend(next.get(&b).into_iter().flatten().copied());
            }
        }
        for sites in facts.param_sites.values_mut() {
            sites.retain(|s| s.is_none_or(|(b, _)| live.contains(&b)));
        }
        for sites in facts.cap_sites.values_mut() {
            sites.retain(|(b, _)| live.contains(b));
        }
        for (c, of) in &copy_of {
            let k_max = program.globals[*of as usize].kind.params();
            for k in 0..k_max {
                if let Some(sites) = facts.param_sites.get(&(*of, k)).cloned() {
                    facts.param_sites.entry((*c, k)).or_default().extend(sites);
                }
            }
        }
        facts.param_sites.retain(|_, s| !s.is_empty());
        facts.cap_sites.retain(|_, s| !s.is_empty());

        // The global each lambda's code belongs to: the one whose body (or
        // whose lambdas' bodies) makes it.
        let mut owner: HashMap<u32, u32> = HashMap::default();
        loop {
            let mut changed = false;
            for (body, l) in &facts.made {
                let o = match body {
                    BodyRef::Global(g) => Some(*g),
                    BodyRef::Lambda(m) => owner.get(m).copied(),
                    BodyRef::Entry => None,
                };
                if let Some(o) = o
                    && !owner.contains_key(l)
                {
                    owner.insert(*l, o);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let owning = |b: BodyRef| match b {
            BodyRef::Global(g) => Some(g),
            BodyRef::Lambda(l) => owner.get(&l).copied(),
            BodyRef::Entry => None,
        };
        let mut graph: HashMap<u32, HashSet<u32>> = HashMap::default();
        for (b, g) in &facts.edges {
            if let Some(o) = owning(*b) {
                graph.entry(o).or_default().insert(*g);
            }
        }
        let recursive = |g: u32| {
            let mut seen = HashSet::default();
            let mut stack: Vec<u32> = graph.get(&g).into_iter().flatten().copied().collect();
            while let Some(h) = stack.pop() {
                if h == g {
                    return true;
                }
                if seen.insert(h) {
                    stack.extend(graph.get(&h).into_iter().flatten().copied());
                }
            }
            false
        };

        // Greatest fixpoint of "known".
        let mut known_param: HashMap<(u32, u32), bool> =
            facts.param_sites.keys().map(|k| (*k, true)).collect();
        let mut known_cap: HashMap<(u32, u32), bool> =
            facts.cap_sites.keys().map(|k| (*k, true)).collect();
        let resolve = |b: BodyRef,
                       o: Origin,
                       kp: &HashMap<(u32, u32), bool>,
                       kc: &HashMap<(u32, u32), bool>| match (b, o) {
            (_, Origin::Known) => true,
            (BodyRef::Global(g), Origin::Param(k)) => kp.get(&(g, k)).copied().unwrap_or(true),
            (BodyRef::Lambda(l), Origin::Captured(i)) => kc.get(&(l, i)).copied().unwrap_or(true),
            _ => false,
        };
        loop {
            let mut changed = false;
            for (key, sites) in &facts.param_sites {
                if known_param[key]
                    && !sites
                        .iter()
                        .all(|s| s.is_some_and(|(b, o)| resolve(b, o, &known_param, &known_cap)))
                {
                    known_param.insert(*key, false);
                    changed = true;
                }
            }
            for (key, sites) in &facts.cap_sites {
                if known_cap[key]
                    && !sites
                        .iter()
                        .all(|(b, o)| resolve(*b, *o, &known_param, &known_cap))
                {
                    known_cap.insert(*key, false);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let some_known = |g: u32, k: u32| {
            facts.param_sites.get(&(g, k)).is_some_and(|sites| {
                sites
                    .iter()
                    .any(|s| s.is_some_and(|(b, o)| resolve(b, o, &known_param, &known_cap)))
            })
        };

        let name = |b: BodyRef| match b {
            BodyRef::Global(g) => program.globals[g as usize].name.to_string(),
            BodyRef::Lambda(l) => match owner.get(&l) {
                Some(g) => format!("{}.λ{l}", program.globals[*g as usize].name),
                None => format!("λ{l}"),
            },
            BodyRef::Entry => "(entry)".to_string(),
        };
        // `STITCHWORT_APPLY_SITES_DEBUG=NAME`: every parameter of the
        // globals whose name contains NAME, with what each call passes.
        if let Ok(pattern) = std::env::var("STITCHWORT_APPLY_SITES_DEBUG") {
            let mut keys: Vec<_> = facts.param_sites.keys().copied().collect();
            keys.sort();
            for (g, k) in keys {
                let gname = &program.globals[g as usize].name;
                if !gname.contains(pattern.as_str()) {
                    continue;
                }
                eprintln!("{gname} param {k}: known {}", known_param[&(g, k)]);
                let _ = &live;
                for s in &facts.param_sites[&(g, k)] {
                    match s {
                        Some((b, o)) => eprintln!(
                            "    from {} passing {o:?} ({})",
                            name(*b),
                            resolve(*b, *o, &known_param, &known_cap)
                        ),
                        None => eprintln!("    used as a function value"),
                    }
                }
            }
            let mut caps: Vec<_> = facts.cap_sites.keys().copied().collect();
            caps.sort();
            for (l, i) in caps {
                let lname = name(BodyRef::Lambda(l));
                if !lname.contains(pattern.as_str()) {
                    continue;
                }
                eprintln!("{lname} capture {i}: known {}", known_cap[&(l, i)]);
                for (b, o) in &facts.cap_sites[&(l, i)] {
                    eprintln!(
                        "    from {} passing {o:?} ({})",
                        name(*b),
                        resolve(*b, *o, &known_param, &known_cap)
                    );
                }
            }
        }
        // What an argument or capture is, for the run-time split of the
        // parameters and captures known at some calls only.
        let copy_key = |g: u32| copy_of.get(&g).copied().unwrap_or(g);
        let res = |b: BodyRef, o: Origin| -> Res {
            match (b, o) {
                (_, Origin::Known) => Res::Known,
                (BodyRef::Global(g), Origin::Param(k)) => {
                    if known_param.get(&(g, k)).copied().unwrap_or(true) {
                        Res::Known
                    } else {
                        Res::Param(copy_key(g), k)
                    }
                }
                (BodyRef::Lambda(l), Origin::Captured(i)) => {
                    if known_cap.get(&(l, i)).copied().unwrap_or(true) {
                        Res::Known
                    } else {
                        Res::Cap(l, i)
                    }
                }
                _ => Res::Unknown,
            }
        };
        let mut out = HashMap::default();
        for (at, body, origin) in &facts.applies {
            let class = match (body, origin) {
                (_, Origin::Known) => Class::KnownHere,
                (BodyRef::Global(g), Origin::Param(k)) => {
                    if known_param.get(&(*g, *k)).copied().unwrap_or(false) {
                        if recursive(*g) {
                            Class::ParamKnownRecursive
                        } else {
                            Class::ParamKnownOther
                        }
                    } else if some_known(*g, *k) {
                        Class::ParamMixed
                    } else {
                        Class::ParamUnknown
                    }
                }
                (BodyRef::Lambda(l), Origin::Captured(i)) => {
                    if known_cap.get(&(*l, *i)).copied().unwrap_or(false) {
                        Class::CapturedKnown
                    } else {
                        Class::CapturedUnknown
                    }
                }
                (_, Origin::LambdaParam) => Class::LambdaParam,
                (_, Origin::Data) => Class::FromData,
                (_, Origin::Result) => Class::Result,
                _ => Class::FromData,
            };
            let key = match res(*body, *origin) {
                r @ (Res::Param(..) | Res::Cap(..)) => Some(r),
                _ => None,
            };
            out.insert(
                *at as usize,
                Site::Apply {
                    class,
                    body: name(*body),
                    key,
                },
            );
        }
        for (at, body, g, origins) in &facts.calls {
            if !live.contains(body) {
                continue;
            }
            let args = origins.iter().map(|o| res(*body, *o)).collect();
            let g = copy_key(*g);
            let own = match body {
                BodyRef::Global(h) => Some(copy_key(*h)),
                BodyRef::Lambda(l) => owner.get(l).map(|h| copy_key(*h)),
                BodyRef::Entry => None,
            } == Some(g);
            out.insert(*at as usize, Site::Call { g, args, own });
        }
        for (at, body, l, origins) in &facts.closures {
            if !live.contains(body) {
                continue;
            }
            let caps = origins.iter().map(|o| res(*body, *o)).collect();
            out.insert(*at as usize, Site::Closure { l: *l, caps });
        }
        out
    }

    /// What an argument passed, or a capture, is: known, unknown, or as
    /// known as a parameter or capture of the passing body that is known at
    /// some calls only.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum Res {
        Known,
        Unknown,
        Param(u32, u32),
        Cap(u32, u32),
    }

    /// A classified instruction.
    #[derive(Clone, Debug)]
    pub enum Site {
        /// An apply; `key`, for one whose head is a parameter or capture not
        /// known at every call, says which.
        Apply {
            class: Class,
            body: String,
            key: Option<Res>,
        },
        /// A call of `g` (`own`: from its own body or lambdas).
        Call {
            g: u32,
            args: Vec<Res>,
            own: bool,
        },
        Closure {
            l: u32,
            caps: Vec<Res>,
        },
    }

    thread_local! {
        /// The program being compiled's classified expressions, by address.
        pub static CLASSES: std::cell::RefCell<HashMap<usize, Site>> =
            std::cell::RefCell::new(HashMap::default());
    }

    /// A site noted while compiling: the kind of instruction (see
    /// [`note`]) and the site, if classified.
    pub type Noted = (u8, Option<Site>);

    thread_local! {
        /// The sites of the body being compiled: instruction and site.
        pub static CURRENT: std::cell::RefCell<Vec<Noted>> =
            const { std::cell::RefCell::new(Vec::new()) };
        /// Those of each body compiled, in the image's order of codes.
        pub static PER_CODE: std::cell::RefCell<Vec<Vec<Noted>>> =
            const { std::cell::RefCell::new(Vec::new()) };
    }

    /// The next `Apply`/`TailApply` (`kind` 0), `Call`/`TailCall` (1) or
    /// `Closure` (2) emitted is for `e`. Sites are matched to instructions
    /// by their order among those of their kind, since the compiler may
    /// insert instructions before one after emitting it.
    pub fn note(e: &Expr, kind: u8) {
        let site = CLASSES.with(|c| c.borrow().get(&(e as *const Expr as usize)).cloned());
        let site = match site {
            None if kind == 0 => {
                let mut text = format!("{e:?}");
                text.truncate(160);
                Some(Site::Apply {
                    class: Class::Unclassified,
                    body: text,
                    key: None,
                })
            }
            other => other,
        };
        CURRENT.with(|c| c.borrow_mut().push((kind, site)));
    }

    /// The body being compiled is done.
    pub fn finish_code() {
        let applies = CURRENT.with(|c| std::mem::take(&mut *c.borrow_mut()));
        PER_CODE.with(|c| c.borrow_mut().push(applies));
    }

    /// The bodies compiled so far were only for a pass to look at.
    pub fn forget_codes() {
        PER_CODE.with(|c| c.borrow_mut().clear());
    }

    /// Per instruction of the image (code's first index plus pc): its site.
    pub struct Table {
        pub starts: Vec<usize>,
        pub sites: Vec<Option<Site>>,
    }

    /// The table of the image compiled last, and of the image being run
    /// ([`activate`]): a run may compile other programs too.
    pub static PENDING: Mutex<Option<Table>> = Mutex::new(None);
    pub static TABLE: Mutex<Option<Table>> = Mutex::new(None);

    /// Counts the image compiled last, which is about to run.
    pub fn activate() {
        let table = PENDING.lock().unwrap().take();
        if let Some(table) = table {
            set_counts(table.starts.clone(), table.sites.len());
            *TABLE.lock().unwrap() = Some(table);
        }
    }
    /// Each code's first instruction's index, and a count per instruction:
    /// the image compiled last (a run may compile more than one; it runs
    /// the last). Leaked, so a count never outlives what it counts.
    pub static COUNTS: std::sync::RwLock<Option<&'static Counts>> = std::sync::RwLock::new(None);

    fn counts() -> Option<&'static Counts> {
        *COUNTS.read().unwrap()
    }

    /// Starts counting `image`'s instructions afresh.
    pub fn set_counts(starts: Vec<usize>, n: usize) {
        let fresh = Box::leak(Box::new((
            starts,
            (0..n).map(|_| AtomicU64::new(0)).collect(),
        )));
        *COUNTS.write().unwrap() = Some(fresh);
    }
    pub static RUNTIME: Mutex<BTreeMap<u32, u64>> = Mutex::new(BTreeMap::new());
    /// Every `Apply` and `TailApply` run, classified or not.
    pub static APPLY_INSTRS: AtomicU64 = AtomicU64::new(0);

    pub fn hit(code: u32, pc: usize) {
        if let Some((starts, counts)) = counts()
            && let Some(start) = starts.get(code as usize)
        {
            counts[start + pc].fetch_add(1, Relaxed);
        }
    }

    pub fn report() -> Vec<String> {
        let table = TABLE.lock().unwrap();
        let Some(table) = table.as_ref() else {
            return vec!["apply sites: no table".to_string()];
        };
        let Some((_, counts)) = counts() else {
            return vec!["apply sites: no counts".to_string()];
        };
        // The share of each partly known parameter's and capture's entries
        // (calls from other bodies, closures made) that pass a known value:
        // a fixpoint from zero.
        let mut weights: HashMap<Res, Vec<(u64, Res)>> = HashMap::default();
        for (i, site) in table.sites.iter().enumerate() {
            let n = counts[i].load(Relaxed);
            if n == 0 {
                continue;
            }
            match site {
                Some(Site::Call {
                    g,
                    args,
                    own: false,
                }) => {
                    for (k, a) in args.iter().enumerate() {
                        weights
                            .entry(Res::Param(*g, k as u32))
                            .or_default()
                            .push((n, *a));
                    }
                }
                Some(Site::Closure { l, caps }) => {
                    for (k, a) in caps.iter().enumerate() {
                        weights
                            .entry(Res::Cap(*l, k as u32))
                            .or_default()
                            .push((n, *a));
                    }
                }
                _ => {}
            }
        }
        let mut share: HashMap<Res, f64> = HashMap::default();
        for _ in 0..50 {
            let value = |r: &Res, share: &HashMap<Res, f64>| match r {
                Res::Known => 1.0,
                Res::Unknown => 0.0,
                other => share.get(other).copied().unwrap_or(0.0),
            };
            let next: HashMap<Res, f64> = weights
                .iter()
                .map(|(key, ws)| {
                    let total: u64 = ws.iter().map(|w| w.0).sum();
                    let known: f64 = ws.iter().map(|(n, r)| *n as f64 * value(r, &share)).sum();
                    (*key, known / total.max(1) as f64)
                })
                .collect();
            share = next;
        }
        let mut by_class: BTreeMap<Class, (u64, usize, f64)> = BTreeMap::new();
        let mut rows: Vec<(u64, Class, &str, f64)> = Vec::new();
        for (i, site) in table.sites.iter().enumerate() {
            if let Some(Site::Apply { class, body, key }) = site {
                let n = counts[i].load(Relaxed);
                let s = key.and_then(|k| share.get(&k).copied()).unwrap_or(0.0);
                let entry = by_class.entry(*class).or_default();
                entry.1 += 1;
                if n > 0 {
                    entry.0 += n;
                    entry.2 += n as f64 * s;
                    rows.push((n, *class, body, s));
                }
            }
        }
        let program: u64 = by_class.values().map(|v| v.0).sum();
        let runtime = RUNTIME.lock().unwrap();
        let rt: u64 = runtime.values().sum();
        let special: u64 = by_class
            .iter()
            .filter(|(c, _)| c.specialisable())
            .map(|(_, v)| v.0)
            .sum();
        let partly: f64 = by_class
            .iter()
            .filter(|(c, _)| !c.specialisable())
            .map(|(_, v)| v.2)
            .sum();
        let all = (program + rt).max(1) as f64;
        let mut lines = vec![
            format!(
                "apply sites: {} applies in all, {program} at program sites, {rt} by the runtime ({} apply instructions run, {} of them unclassified)",
                program + rt,
                APPLY_INSTRS.load(Relaxed),
                APPLY_INSTRS.load(Relaxed).saturating_sub(program)
            ),
            format!(
                "specialisable: {special} known at every call ({:.1}% of all); with the run-time split of partly known ones, {:.0} ({:.1}% of all)",
                100.0 * special as f64 / all,
                special as f64 + partly,
                100.0 * (special as f64 + partly) / all
            ),
        ];
        lines.push(
            "by class (applies, static sites, specialisable?, of them from known entries):"
                .to_string(),
        );
        for (class, (n, sites, est)) in &by_class {
            lines.push(format!(
                "  {n:>14}  {sites:>5}  {}  {:>14.0}  {}",
                if class.specialisable() { "yes" } else { "no " },
                est,
                class.name()
            ));
        }
        lines.push("runtime applies by machine.rs line:".to_string());
        for (line, n) in runtime.iter() {
            lines.push(format!("  {n:>14}  line {line}"));
        }
        rows.sort_by_key(|r| std::cmp::Reverse(r.0));
        lines.push("top sites (applies, class, share from known entries, body):".to_string());
        for (n, class, name, s) in rows.into_iter().take(25) {
            lines.push(format!("  {n:>14}  {:<55}  {s:.2}  {name}", class.name()));
        }
        lines
    }
}

#[cfg(feature = "apply-sites")]
pub use enabled::*;

/// Whether this build counts.
pub const ENABLED: bool = cfg!(feature = "apply-sites");

/// One classified `Call`, `TailCall` or `Closure` instruction run, at `pc`
/// of code `code`.
#[inline(always)]
pub fn hit_site(code: u32, pc: usize) {
    #[cfg(feature = "apply-sites")]
    enabled::hit(code, pc);
    #[cfg(not(feature = "apply-sites"))]
    let _ = (code, pc);
}

/// One `Apply` or `TailApply` instruction run, at `pc` of code `code`.
#[inline(always)]
pub fn hit_apply(code: u32, pc: usize) {
    #[cfg(feature = "apply-sites")]
    {
        enabled::APPLY_INSTRS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        enabled::hit(code, pc);
    }
    #[cfg(not(feature = "apply-sites"))]
    let _ = (code, pc);
}

/// One apply by the runtime, from source line `line` of the machine.
#[inline(always)]
pub fn hit_runtime(line: u32) {
    #[cfg(feature = "apply-sites")]
    {
        *enabled::RUNTIME.lock().unwrap().entry(line).or_insert(0) += 1;
    }
    #[cfg(not(feature = "apply-sites"))]
    let _ = line;
}

/// Prints the report to standard error if this build counts and
/// `STITCHWORT_APPLY_SITES` is set.
pub fn print_if_asked() {
    #[cfg(feature = "apply-sites")]
    if stitchwort_core::env_flag::env_flag("STITCHWORT_APPLY_SITES") {
        for line in enabled::report() {
            eprintln!("{line}");
        }
    }
}
