//! The programs of `fuzz_copies`: small, well typed by construction, about
//! arrays and who holds them.
//!
//! A program is a list of definitions ending in `f`, whose time and copies
//! are compared. An expression is made for a type and a scope, so it checks;
//! it is kept as a tree of typed pieces of text ([`Node`]), which is all the
//! shrinker needs. The generator knows the language, not the analysis: no
//! shape is left out because `consume.rs` doesn't handle it.
//!
//! **Used later or not.** `keep` is the chance, drawn for each program, that
//! a variable stays in scope once an expression has used it: at a low one
//! most arrays are used once and change in place, at a high one most are
//! used again.
//!
//! **Known causes.** A program can be made without any of the known causes
//! of an uncharged copy ([`Without`]), its other choices the same.

mod aimed;
mod change;

use std::fmt::Write as _;
use std::rc::Rc;
use std::slice::from_ref;

pub use change::Change;

/// xorshift64*, as in the other fuzzers.
#[derive(Clone)]
pub struct Rng(u64);

impl Rng {
    /// The generator of case `case` of `seed`: each case has its own, so one
    /// can be made without those before it.
    pub fn for_case(seed: u64, case: u64) -> Rng {
        // splitmix64, whose neighbouring inputs give unrelated outputs.
        let mut z = seed ^ case.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        Rng((z ^ (z >> 31)) | 1)
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

/// The types programs are made of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Nat,
    /// `Array Nat`, the array everything is about.
    Arr,
    /// `Array (Array Nat)`.
    Nested,
    /// `{ arr: Array Nat, tag: Nat }`.
    Box,
    /// `{ left: Array Nat, right: Array Nat }`.
    Duo,
    /// `{ box: Box, spare: Option (Array Nat) }`.
    Crate,
    /// `One x | Two x y | Zilch`.
    Shape,
    /// A list of arrays as a type of the program's own.
    Chain,
    /// One array, in a type with an index.
    Index,
    /// The program's own record, with an instance of its own.
    Own,
    /// A polymorphic definition's type parameter `t`.
    Var,
    Opt(Rc<Ty>),
    List(Rc<Ty>),
    Pair(Rc<Ty>, Rc<Ty>),
    /// `{ item: t, extra: Nat }`.
    Gen(Rc<Ty>),
    /// An array after a field that is a proof.
    Sure,
    /// The program's own record of a `t` and an array, whose instance needs
    /// one of `t`.
    Par(Rc<Ty>),
    Fun(Vec<Ty>, Rc<Ty>),
}

use Ty::{
    Arr, Chain, Crate, Duo, Fun, Gen, Index, List, Nat, Nested, Opt, Own, Pair, Par, Shape, Sure,
    Var,
};

impl Ty {
    /// Whether there is an instance of `Bump` for it.
    fn bumps(&self) -> bool {
        match self {
            Arr | Ty::Box | Own => true,
            Gen(t) | Par(t) => t.bumps(),
            _ => false,
        }
    }

    /// A small new value of the type, if there is one of it to write down.
    fn small(&self) -> Option<String> {
        let empty = "Array.replicate 2 0";
        Some(match self {
            Nat | Var | Fun(..) => return None,
            Arr => format!("({empty})"),
            Nested => format!("[{empty}].toArray"),
            Ty::Box => format!("{{ arr = {empty}, tag = 0 }}"),
            Duo => format!("{{ left = {empty}, right = {empty} }}"),
            Crate => format!("{{ box = {{ arr = {empty}, tag = 0 }}, spare = None }}"),
            Shape => "Zilch".into(),
            Chain => "End".into(),
            Index => format!("ICons ({empty}) INil"),
            Own => format!("{{ data = {empty}, other = {empty}, count = 0 }}"),
            Sure => format!("{{ sure = byComputing, arr = {empty} }}"),
            Opt(_) => "None".into(),
            List(_) => "[]".into(),
            Pair(a, b) => {
                let or_zero = |t: &Ty| match t {
                    Nat => Some("0".to_string()),
                    t => t.small(),
                };
                format!("({}, {})", or_zero(a)?, or_zero(b)?)
            }
            Gen(t) => format!("{{ item = {}, extra = 0 }}", t.small()?),
            Par(t) => format!("{{ item = {}, more = {empty} }}", t.small()?),
        })
    }

    /// The type as an argument is written: in brackets unless one word.
    fn atom(&self, own: &str) -> String {
        let text = self.text(own);
        if text.contains(' ') && !text.starts_with('(') {
            format!("({text})")
        } else {
            text
        }
    }

    /// The type, with `own` the name of the program's own record.
    fn text(&self, own: &str) -> String {
        match self {
            Nat => "Nat".into(),
            Arr => "Array Nat".into(),
            Nested => "Array (Array Nat)".into(),
            Ty::Box => "Box".into(),
            Duo => "Duo".into(),
            Crate => "Crate".into(),
            Shape => "Shape".into(),
            Chain => "Chain".into(),
            Index => "Index 1".into(),
            Sure => "Sure".into(),
            Par(t) => format!("{} {}", own.replace("Own", "Par"), t.atom(own)),
            Own => own.into(),
            Var => "t".into(),
            Opt(t) => format!("Option {}", t.atom(own)),
            List(t) => format!("List {}", t.atom(own)),
            Pair(a, b) => format!("({}, {})", a.text(own), b.text(own)),
            Gen(t) => format!("Gen {}", t.atom(own)),
            Fun(args, ret) => {
                let mut text = String::new();
                for a in args {
                    let a = match a {
                        Fun(..) => format!("({})", a.text(own)),
                        _ => a.text(own),
                    };
                    let _ = write!(text, "{a} → ");
                }
                text + &ret.text(own)
            }
        }
    }

    fn has_var(&self) -> bool {
        match self {
            Var => true,
            Opt(t) | List(t) | Gen(t) | Par(t) => t.has_var(),
            Pair(a, b) => a.has_var() || b.has_var(),
            Fun(args, ret) => args.iter().any(Ty::has_var) || ret.has_var(),
            _ => false,
        }
    }

    /// The type with `to` for its type parameter.
    fn at(&self, to: &Ty) -> Ty {
        let rc = |t: &Rc<Ty>| Rc::new(t.at(to));
        match self {
            Var => to.clone(),
            Opt(t) => Opt(rc(t)),
            List(t) => List(rc(t)),
            Gen(t) => Gen(rc(t)),
            Par(t) => Par(rc(t)),
            Pair(a, b) => Pair(rc(a), rc(b)),
            Fun(args, ret) => Fun(args.iter().map(|a| a.at(to)).collect(), rc(ret)),
            other => other.clone(),
        }
    }

    /// What its type parameter must be for it to be `wanted`: `Some(None)`
    /// if it is `wanted` whatever it is.
    fn matching(&self, wanted: &Ty) -> Option<Option<Ty>> {
        if self == wanted && !self.has_var() {
            return Some(None);
        }
        match (self, wanted) {
            (Var, w) => Some(Some(w.clone())),
            (Opt(t), Opt(w)) | (List(t), List(w)) | (Gen(t), Gen(w)) | (Par(t), Par(w)) => {
                t.matching(w)
            }
            (Pair(a, b), Pair(x, y)) => match (a.matching(x)?, b.matching(y)?) {
                (Some(l), Some(r)) => (l == r).then_some(Some(l)),
                (l, r) => Some(l.or(r)),
            },
            _ => None,
        }
    }
}

fn opt(t: Ty) -> Ty {
    Opt(Rc::new(t))
}

fn list(t: Ty) -> Ty {
    List(Rc::new(t))
}

fn pair(a: Ty, b: Ty) -> Ty {
    Pair(Rc::new(a), Rc::new(b))
}

fn fun(args: Vec<Ty>, ret: Ty) -> Ty {
    Fun(args, Rc::new(ret))
}

/// A piece of an expression: text, or a smaller expression.
#[derive(Clone, Debug)]
enum Part {
    Text(String),
    Sub(Node),
}

/// An expression of type `ty`, bracketed so that it stands anywhere.
#[derive(Clone, Debug)]
pub struct Node {
    ty: Ty,
    parts: Vec<Part>,
    /// Whether it is a function given as a value otherwise than as a lambda.
    named: bool,
}

/// Which known causes of an uncharged copy a program is made without.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Without {
    /// No named, partly applied or composed function as a value: each is
    /// written as a lambda, `x => g x` for `g`.
    pub named_functions: bool,
    /// No ring or chain of functions longer than [`SHORT`].
    pub long_rings: bool,
    /// No call in the methods of an instance.
    pub calling_methods: bool,
    /// No lambda applied where it is written, by a pipe or a composition:
    /// each is a `let` of its parameter.
    pub applied_lambdas: bool,
    /// No item read out of an array of arrays: each read finds nothing.
    pub items_of_arrays: bool,
    /// No use of a parameter of a lambda after its first: each such
    /// parameter is hidden by a new, small value.
    pub later_parameters: bool,
    /// No `set` or `push` in the value of a `let`: a call of a definition
    /// that does it instead.
    pub changes_in_lets: bool,
    /// The same everywhere: how the value of such a `let` is written.
    changes: bool,
}

impl Without {
    pub const NOTHING: Without = Without {
        named_functions: false,
        long_rings: false,
        calling_methods: false,
        applied_lambdas: false,
        items_of_arrays: false,
        later_parameters: false,
        changes_in_lets: false,
        changes: false,
    };

    /// Without what either is without.
    pub fn and(self, other: Without) -> Without {
        Without {
            named_functions: self.named_functions || other.named_functions,
            long_rings: self.long_rings || other.long_rings,
            calling_methods: self.calling_methods || other.calling_methods,
            applied_lambdas: self.applied_lambdas || other.applied_lambdas,
            items_of_arrays: self.items_of_arrays || other.items_of_arrays,
            later_parameters: self.later_parameters || other.later_parameters,
            changes_in_lets: self.changes_in_lets || other.changes_in_lets,
            changes: self.changes || other.changes,
        }
    }

    /// For the value of a `let`.
    fn in_let(self) -> Without {
        Without {
            changes: self.changes || self.changes_in_lets,
            ..self
        }
    }
}

/// The longest ring or chain in a program made without long ones: shorter
/// than any bound on them the analysis could have.
const SHORT: usize = 3;

impl Node {
    /// The two functions of a composition, the first to run first.
    fn composed(&self) -> Option<(&Node, &Node)> {
        use Part::{Sub, Text};
        match self.parts.as_slice() {
            [Text(_), Sub(f), Text(by), Sub(g), Text(_)] if by == " >> " => Some((f, g)),
            [Text(_), Sub(g), Text(by), Sub(f), Text(_)] if by == " << " => Some((f, g)),
            _ => None,
        }
    }

    /// The functions it applies to a value, the first to run first, and the
    /// value, if it is a pipe or a composition applied.
    fn applied(&self) -> Option<(Vec<&Node>, &Node)> {
        use Part::{Sub, Text};
        match self.parts.as_slice() {
            [Text(_), Sub(x), Text(by), Sub(f), Text(_)] if by == " |> " => Some((vec![f], x)),
            [Text(open), Sub(f), Text(by), Sub(x), Text(_)]
                if open == "(" && by == " " && matches!(f.ty, Fun(..)) =>
            {
                Some((vec![f], x))
            }
            [Text(_), Sub(f), Text(by), Sub(g), Text(_), Sub(x), Text(_)] => match by.as_str() {
                " >> " => Some((vec![f, g], x)),
                " << " => Some((vec![g, f], x)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The function applied to `value`, with a `let` for a lambda's
    /// parameter.
    fn write_applied(&self, value: &str, without: Without, own: &str) -> String {
        if let Some((f, g)) = self.composed() {
            let first = f.write_applied(value, without, own);
            return g.write_applied(&first, without, own);
        }
        let mut out = String::new();
        if let [Part::Text(start), Part::Sub(body), Part::Text(_)] = self.parts.as_slice()
            && let Some(x) = start
                .strip_prefix("((")
                .and_then(|s| s.strip_suffix(") => "))
        {
            let _ = write!(out, "(let {x} := {value}; ");
            body.write(without, own, &mut out);
        } else {
            self.write_parts(without, own, &mut out);
            // A section, `(.set 0 1)`, is a lambda too: `(x.set 0 1)`.
            return match out.strip_prefix("(.") {
                Some(rest) => format!("(({value}).{rest}"),
                None => format!("({out} {value})"),
            };
        }
        out.push(')');
        out
    }

    fn write_parts(&self, without: Without, own: &str, out: &mut String) {
        // `(x).set i v` as `putAt x i v`.
        if without.changes
            && self.ty == Arr
            && let [
                Part::Text(open),
                Part::Sub(array),
                Part::Text(change),
                rest @ ..,
            ] = self.parts.as_slice()
            && open == "(("
            && let Some((name, change)) = [(").set ", "putAt"), (").push ", "putLast")]
                .iter()
                .find_map(|(native, name)| Some((name, change.strip_prefix(native)?)))
        {
            let _ = write!(out, "({name} ");
            array.write(without, own, out);
            let _ = write!(out, " {change}");
            for part in rest {
                match part {
                    Part::Text(text) => out.push_str(text),
                    Part::Sub(node) => node.write(without, own, out),
                }
            }
            return;
        }
        // The value of a `let` is the first expression after it.
        let mut after_let = false;
        for part in &self.parts {
            match part {
                Part::Text(text) => {
                    after_let = (text.rfind("let ")).is_some_and(|at| !text[at..].contains(';'));
                    out.push_str(text);
                }
                Part::Sub(node) if after_let => {
                    after_let = false;
                    node.write(without.in_let(), own, out);
                }
                Part::Sub(node) => node.write(without, own, out),
            }
        }
    }

    fn write(&self, without: Without, own: &str, out: &mut String) {
        if without.applied_lambdas
            && let Some((functions, x)) = self.applied()
        {
            // Each is a `let` now, or its value.
            let without = without.in_let();
            let mut value = String::new();
            x.write(without, own, &mut value);
            for f in functions {
                value = f.write_applied(&value, without, own);
            }
            out.push_str(&value);
            return;
        }
        if without.items_of_arrays
            && let [Part::Text(_), Part::Sub(outer), Part::Text(read), rest @ ..] =
                self.parts.as_slice()
            && outer.ty == Nested
            && read.starts_with(").get")
        {
            match rest.first() {
                Some(Part::Sub(or)) => or.write(without, own, out),
                _ => out.push_str("None"),
            }
            return;
        }
        let eta = match &self.ty {
            Fun(args, _) if without.named_functions && self.named => Some(args),
            _ => None,
        };
        if let Some([arg]) = eta.map(Vec::as_slice)
            && without.applied_lambdas
        {
            let applied = self.write_applied("q0", without, own);
            let _ = write!(out, "((q0: {}) => {applied})", arg.text(own));
            return;
        }
        // A lambda's later parameters, each hidden by a new value.
        let hidden = |names: &[String], args: &[Ty], out: &mut String| {
            for (name, ty) in names.iter().zip(args).skip(1) {
                if let Some(small) = ty.small() {
                    let _ = write!(out, "let {name}: {} := {small}; ", ty.text(own));
                }
            }
        };
        if let Some(args) = eta {
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                let _ = write!(out, "(q{i}: {}) => ", a.text(own));
            }
            if without.later_parameters {
                out.push('(');
                let names: Vec<String> = (0..args.len()).map(|i| format!("q{i}")).collect();
                hidden(&names, args, out);
            }
        }
        if without.later_parameters
            && let Fun(args, _) = &self.ty
            && let [Part::Text(start), Part::Sub(body), Part::Text(end)] = self.parts.as_slice()
            && let Some(binders) = start.strip_prefix("((").filter(|s| s.ends_with(") => "))
        {
            let names: Vec<String> = (binders.split(") => ("))
                .filter_map(|b| Some(b.split_once(':')?.0.to_string()))
                .collect();
            out.push_str(start);
            out.push('(');
            hidden(&names, args, out);
            body.write(without, own, out);
            out.push(')');
            out.push_str(end);
        } else {
            self.write_parts(without, own, out);
        }
        if let Some(args) = eta {
            for i in 0..args.len() {
                let _ = write!(out, " q{i}");
            }
            out.push_str(if without.later_parameters { "))" } else { ")" });
        }
    }

    /// Whether it is a definition given some of its arguments.
    fn partly_applied(&self) -> bool {
        self.named
            && matches!(self.parts.first(), Some(Part::Text(t)) if t.starts_with("(") && t.len() > 1)
    }

    fn size(&self) -> usize {
        1 + self.subs().map(Node::size).sum::<usize>()
    }

    fn subs(&self) -> impl Iterator<Item = &Node> {
        self.parts.iter().filter_map(|p| match p {
            Part::Sub(n) => Some(n),
            Part::Text(_) => None,
        })
    }

    /// The expressions of its own type below it, nearest first.
    fn same_type_below<'a>(&'a self, ty: &Ty, out: &mut Vec<&'a Node>) {
        for sub in self.subs() {
            if sub.ty == *ty {
                out.push(sub);
            }
            sub.same_type_below(ty, out);
        }
    }

    /// Every way to make it smaller at one place: the place's expression
    /// replaced by one below it, or by a small one, of its type.
    fn smaller(&self, out: &mut Vec<Node>) {
        let mut below = Vec::new();
        self.same_type_below(&self.ty, &mut below);
        out.extend(below.into_iter().take(12).cloned());
        let least = match &self.ty {
            Nat => Some("0"),
            Arr => Some("(Array.replicate 2 0)"),
            Opt(_) => Some("None"),
            Shape => Some("Zilch"),
            Fun(args, ret) if args == &[Arr] && **ret == Arr => Some("(.set 0 1)"),
            _ => None,
        };
        if let Some(least) = least
            && !(self.parts.len() == 1 && matches!(&self.parts[0], Part::Text(t) if t == least))
            && self.size() > 1
        {
            out.push(text(self.ty.clone(), least));
        }
        for (i, part) in self.parts.iter().enumerate() {
            let Part::Sub(sub) = part else { continue };
            let mut subs = Vec::new();
            sub.smaller(&mut subs);
            out.extend(subs.into_iter().map(|n| {
                let mut whole = self.clone();
                whole.parts[i] = Part::Sub(n);
                whole
            }));
        }
    }
}

/// An expression that is only text.
fn text(ty: Ty, t: impl Into<String>) -> Node {
    Node {
        ty,
        parts: vec![Part::Text(t.into())],
        named: false,
    }
}

/// `format` with `subs` for its `@`s.
fn node(ty: Ty, format: &str, subs: Vec<Node>) -> Node {
    let mut parts = Vec::new();
    let mut subs = subs.into_iter();
    for (i, piece) in format.split('@').enumerate() {
        if i > 0 {
            parts.push(Part::Sub(subs.next().expect("an expression for each @")));
        }
        if !piece.is_empty() {
            parts.push(Part::Text(piece.to_string()));
        }
    }
    assert!(subs.next().is_none(), "an @ for each expression");
    Node {
        ty,
        parts,
        named: false,
    }
}

/// How a parameter is given in a call.
#[derive(Clone, Debug)]
enum Mode {
    Any,
    /// This text, always: the smaller fuel of a recursive call.
    Fixed(String),
    /// A number, at most this.
    Fuel(usize),
    /// Has a default: may be left out, or named.
    Default,
}

#[derive(Clone, Debug)]
struct Param {
    name: String,
    ty: Ty,
    mode: Mode,
}

/// A function that can be called.
#[derive(Clone, Debug)]
struct Sig {
    name: String,
    params: Vec<Param>,
    ret: Ty,
    /// Whether it may fail (`{Fail}`).
    fails: bool,
    /// How many more calls of it may be written (a recursive one's).
    calls: usize,
    /// Whether it needs an instance of `Bump` for its type parameter.
    bumps: bool,
}

impl Sig {
    /// Whether it can be used with `at` for its type parameter.
    fn fits(&self, at: &Option<Ty>) -> bool {
        !self.bumps || at.as_ref().unwrap_or(&Arr).bumps()
    }

    /// How many parameters it has before those with defaults, which are the
    /// last.
    fn given(&self) -> usize {
        (self.params.iter())
            .filter(|p| !matches!(p.mode, Mode::Default))
            .count()
    }
}

/// A definition of a program: text around the expressions it is made of.
#[derive(Clone, Debug)]
struct Def {
    /// Its names start with this, for finding who uses it.
    name: String,
    body: Node,
}

/// A program: `f` is its last definition.
#[derive(Clone, Debug)]
pub struct Program {
    defs: Vec<Def>,
    /// `f`'s arguments, for arrays built by `@ n`.
    args: Vec<String>,
    /// The prefix of its names.
    pub prefix: String,
    pub fails: bool,
    pub without: Without,
}

impl Program {
    /// A program written by hand: `source` defines `fc0'` with one
    /// parameter, an array, and may use the prelude.
    pub fn fixed(source: &str) -> Program {
        Program {
            defs: vec![Def {
                name: "fc0'".into(),
                body: text(Var, source),
            }],
            args: vec!["@".into()],
            prefix: "c0".into(),
            fails: false,
            without: Without::NOTHING,
        }
    }

    fn own(&self) -> String {
        own_name(&self.prefix)
    }

    /// The definitions, as source.
    pub fn source(&self) -> String {
        let own = self.own();
        let mut out = String::new();
        for def in &self.defs {
            def.body.write(self.without, &own, &mut out);
            out.push('\n');
        }
        out
    }

    /// `f`'s arguments, their arrays built by `array` (a function of the
    /// size) at sizes of `size` and a little over: each its own, so that no
    /// two are one array.
    pub fn args(&self, array: &str, size: &str) -> String {
        let mut next = 0;
        let args: Vec<String> = (self.args.iter())
            .map(|arg| {
                let mut out = String::new();
                for (i, piece) in arg.split('@').enumerate() {
                    if i > 0 {
                        let _ = write!(out, "({array} ({size} + {next}))");
                        next += 1;
                    }
                    out.push_str(piece);
                }
                out
            })
            .collect();
        args.join(" ")
    }

    /// The kinds of thing it has in it, of those that make a difference to
    /// what is known of who holds an array.
    pub fn shapes(&self) -> Vec<&'static str> {
        // The program's own record and its instance are in every one.
        let written = self.source();
        let source = (written.split("\n"))
            .skip_while(|line| !line.starts_with("def "))
            .collect::<Vec<_>>()
            .join("\n");
        let has = |words: &[&str]| words.iter().any(|w| source.contains(w));
        let mut found = Vec::new();
        for (shape, words) in [
            ("a group that recurses", &["| Succ j => ", "(n / 2)"][..]),
            ("a fold", &["foldLeft", "foldRight"]),
            (
                "an array out of an array",
                &["].toArray", "].getOr 0", ").modify 0 ("],
            ),
            ("a map", &["Map."]),
            ("an instance's method", &["Bump.", "bumpA"]),
            (
                "a callback called twice",
                &["callTwice", "callBoth", "iter "],
            ),
            ("a callback that gives its result", &["(give", "(pass"]),
            (
                "a map, flatMap or filterMap of a list or option",
                &[").map ", ").flatMap ", ").filterMap ", "[for ", " <- "],
            ),
            ("an `if`", &["(if "]),
            ("two values matched at once", &[", Some m"]),
            (
                "a record updated",
                &[" | arr = ", " | left = ", " | data = "],
            ),
            ("a pipe or a composition", &[" |> ", " >> ", " << "]),
            ("a pop", &[").pop"]),
            ("a `shared` constant", &["shared"]),
        ] {
            if has(words) {
                found.push(shape);
            }
        }
        if found.is_empty() {
            found.push("none of these");
        }
        found
    }

    pub fn size(&self) -> usize {
        self.defs.iter().map(|d| 3 + d.body.size()).sum()
    }

    /// The program under another prefix: its names all start with it.
    pub fn renamed(&self, prefix: &str) -> Program {
        fn rename(node: &mut Node, from: &str, to: &str) {
            for part in &mut node.parts {
                match part {
                    Part::Text(t) => *t = t.replace(from, to),
                    Part::Sub(n) => rename(n, from, to),
                }
            }
        }
        let mut out = self.clone();
        for def in &mut out.defs {
            def.name = def.name.replace(&self.prefix, prefix);
            rename(&mut def.body, &self.prefix, prefix);
        }
        for arg in &mut out.args {
            *arg = arg.replace(&self.prefix, prefix);
        }
        out.prefix = prefix.to_string();
        out
    }

    /// Every program one step smaller: a definition nothing names left out,
    /// or an expression replaced by a smaller one. Some may not check.
    pub fn smaller(&self) -> Vec<Program> {
        let own = self.own();
        let mut out = Vec::new();
        let texts: Vec<String> = (self.defs.iter())
            .map(|d| {
                let mut t = String::new();
                d.body.write(self.without, &own, &mut t);
                t
            })
            .collect();
        for i in 0..self.defs.len() - 1 {
            let used = texts
                .iter()
                .enumerate()
                .any(|(j, t)| j != i && t.contains(&self.defs[i].name));
            if !used {
                let mut p = self.clone();
                p.defs.remove(i);
                out.push(p);
            }
        }
        for i in 0..self.defs.len() {
            // The definition's own text isn't an expression: only what is
            // in it is replaced.
            let body = &self.defs[i].body;
            for (j, part) in body.parts.iter().enumerate() {
                let Part::Sub(sub) = part else { continue };
                let mut subs = Vec::new();
                sub.smaller(&mut subs);
                out.extend(subs.into_iter().map(|n| {
                    let mut p = self.clone();
                    p.defs[i].body.parts[j] = Part::Sub(n);
                    p
                }));
            }
        }
        out.retain(|p| p.size() < self.size());
        out.sort_by_key(Program::size);
        out
    }
}

fn own_name(prefix: &str) -> String {
    format!("Own{prefix}")
}

/// What every program can use.
pub const PRELUDE: &str = "import Std (Array, Fail, Function, List, Map, Nat, Option, Pair, State)

type Box = { arr: Array Nat, tag: Nat }
type Duo = { left: Array Nat, right: Array Nat }
type Crate = { box: Box, spare: Option (Array Nat) }
type Shape = | One (x: Array Nat) | Two (x: Array Nat) (y: Array Nat) | Zilch
type Chain = | End | Link (item: Array Nat) (rest: Chain)
type Gen (t: Type) = { item: t, extra: Nat }
type Index: Nat -> Type =
  | INil: Index 0
  | ICons (arr: Array Nat) (rest: Index n): Index (Succ n)
type Sure = { sure: 1 = 1, arr: Array Nat }
def shared: Array Nat := Array.replicate 1000 0
type Ops = { change: Array Nat → Array Nat, read: Array Nat → Nat }

interface Bump (t: Type) = {
  bump: t → t,
  weigh: t → Nat,
  bumpTwice: t → t
}
def again [t: Type] (a: Array t): Array t := match a.pop with
  | Some (rest, x) => rest.push x
  | None => a
instance bumpArr: Bump (Array t) := { bump = a => again a, weigh = a => a.size, bumpTwice = a => again (again a) }
instance bumpBox: Bump Box := {
  bump = b => { b | arr = b.arr.push 1 },
  weigh = b => b.arr.size,
  bumpTwice = b => { b | arr = (b.arr.push 1).push b.tag }
}
instance bumpGen [t: Type] [auto inner: Bump t]: Bump (Gen t) := {
  bump = g => { g | item = Bump.bump g.item },
  weigh = g => Bump.weigh g.item + g.extra,
  bumpTwice = g => { g | item = Bump.bumpTwice g.item }
}

def bumpAny [t: Type] [auto inner: Bump t] (x: t): t := Bump.bump x
def bumpAndWeigh [t: Type] [auto inner: Bump t] (x: t): (t, Nat) := (Bump.bump x, Bump.weigh x)
def setAt (i: Nat) (a: Array Nat): Array Nat := a.set i 1
def setIn (a: Array Nat) (i: Nat := 0) (v: Nat := 1): Array Nat := a.set i v
def setBoth (a b: Array Nat): Array Nat := (a.set 0 1).set 1 (b.set 0 2).size
def call [t: Type] (f: t → t) (x: t): t := f x
def callOn [t: Type] (x: t) (f: t → t): t := f x
def callTwice [t: Type] (f: t → t) (x: t): t := f (f x)
def callKeep [t: Type] (f: t → t) (x: t): (t, t) := (f x, x)
def callIf [t: Type] (f: t → t) (c: Nat) (x: t): t := if c > 3 then f x else x
def callBoth [t: Type] (f: t → t) (g: t → t) (x: t): (t, t) := (f x, g x)
def iter [t: Type] (n: Nat) (f: t → t) (x: t): t := match n with
  | Zero => x
  | Succ k => iter k f (f x)
def callArr (f: Array Nat → Array Nat) (x: Array Nat): Array Nat := f x
def readWith (f: Array Nat → Nat) (x: Array Nat): Nat := f x
def readAfter (f: Array Nat → Array Nat) (x: Array Nat): Nat := (f x).size + x.size
def putAt (a: Array Nat) (i v: Nat): Array Nat := a.set i v
def putLast (a: Array Nat) (v: Nat): Array Nat := a.push v
type Shelf = { map: Map Nat (Array Nat), tag: Nat }
def give [t: Type] (f: Nat → t): t := f 0
def giveTwo [t: Type] (f: Nat → t): (t, t) := (f 0, f 1)
def giveDeep [t: Type] (n: Nat) (f: Nat → t): t := match n with
  | Zero => f 0
  | Succ k => giveDeep k f
def pass [t: Type] (f: Array Nat → t) (x: Array Nat): t := f x
";

fn prelude_sigs() -> Vec<Sig> {
    let tt = || fun(vec![Var], Var);
    let any = |name: &str, params: Vec<(&str, Ty)>, ret: Ty| Sig {
        name: name.into(),
        params: (params.into_iter())
            .map(|(name, ty)| Param {
                name: name.into(),
                ty,
                mode: Mode::Any,
            })
            .collect(),
        ret,
        fails: false,
        calls: usize::MAX,
        bumps: false,
    };
    let mut set_in = any("setIn", vec![("a", Arr), ("i", Nat), ("v", Nat)], Arr);
    set_in.params[1].mode = Mode::Default;
    set_in.params[2].mode = Mode::Default;
    let mut iter = any("iter", vec![("n", Nat), ("f", tt()), ("x", Var)], Var);
    iter.params[0].mode = Mode::Fuel(3);
    vec![
        any("setAt", vec![("i", Nat), ("a", Arr)], Arr),
        set_in,
        any("setBoth", vec![("a", Arr), ("b", Arr)], Arr),
        any("call", vec![("f", tt()), ("x", Var)], Var),
        any("callOn", vec![("x", Var), ("f", tt())], Var),
        any("callTwice", vec![("f", tt()), ("x", Var)], Var),
        any("callKeep", vec![("f", tt()), ("x", Var)], pair(Var, Var)),
        any("callIf", vec![("f", tt()), ("c", Nat), ("x", Var)], Var),
        any(
            "callBoth",
            vec![("f", tt()), ("g", tt()), ("x", Var)],
            pair(Var, Var),
        ),
        iter,
        any("callArr", vec![("f", fun(vec![Arr], Arr)), ("x", Arr)], Arr),
        any(
            "readWith",
            vec![("f", fun(vec![Arr], Nat)), ("x", Arr)],
            Nat,
        ),
        any(
            "readAfter",
            vec![("f", fun(vec![Arr], Arr)), ("x", Arr)],
            Nat,
        ),
    ]
}

/// A variable in scope.
#[derive(Clone, Debug)]
struct Local {
    name: String,
    ty: Ty,
    /// Used, and not to be used again.
    gone: bool,
}

type Scope = Vec<Local>;

pub struct Maker {
    rng: Rng,
    prefix: String,
    sigs: Vec<Sig>,
    defs: Vec<Def>,
    /// The chance, in percent, that a variable stays once used.
    keep: usize,
    /// How many expressions may still be made in this definition.
    budget: i64,
    names: usize,
    /// Whether the program may fail, and whether this place may.
    fails: bool,
    may_fail: bool,
    /// Whether this definition has an instance of `Bump` for its type
    /// parameter.
    bumps: bool,
    without: Without,
}

/// The chance, in percent, of a shape no function with a time can have
/// (handled effects, functions in data): enough to notice if one gets a
/// time, too little to cost many programs theirs.
const UNTIMED: usize = 1;

/// The program of case `case` of `seed`, its names marked with `prefix`.
/// Made without a cause, it is the same program but for that.
pub fn program(seed: u64, case: u64, prefix: &str, without: Without) -> Program {
    let mut rng = Rng::for_case(seed, case);
    let keep = *rng.pick(&[20, 60, 90, 97, 100]);
    let fails = rng.chance(12);
    let mut sigs = prelude_sigs();
    // They can make a value of any type, so they'd be in every program.
    if rng.chance(40) {
        sigs.extend(aimed::callback_sigs());
    }
    let maker = Maker {
        rng,
        prefix: prefix.to_string(),
        sigs,
        defs: Vec::new(),
        keep,
        budget: 0,
        names: 0,
        fails,
        may_fail: false,
        bumps: false,
        without,
    };
    maker.program()
}

impl Maker {
    fn fresh(&mut self, base: &str) -> String {
        self.names += 1;
        format!("{base}{}", self.names)
    }

    /// A name to bind: sometimes one already bound, which it then hides.
    fn binder(&mut self, scope: &mut Scope) -> String {
        if !scope.is_empty() && self.rng.chance(12) {
            let name = scope[self.rng.below(scope.len())].name.clone();
            // A type parameter's value may be the only one there is.
            if scope.iter().all(|l| l.name != name || !l.ty.has_var()) {
                scope.retain(|l| l.name != name);
                return name;
            }
        }
        self.fresh("x")
    }

    fn bind(&mut self, scope: &mut Scope, ty: &Ty) -> String {
        let name = self.binder(scope);
        scope.push(Local {
            name: name.clone(),
            ty: ty.clone(),
            gone: false,
        });
        name
    }

    /// A type for a parameter, a result or a `let`.
    fn a_type(&mut self) -> Ty {
        match self.rng.below(100) {
            0..=24 => Arr,
            25..=26 => Sure,
            27..=29 => Par(Rc::new(if self.rng.chance(50) { Arr } else { Ty::Box })),
            30..=41 => Ty::Box,
            42..=49 => Duo,
            50..=59 => opt(Arr),
            60..=67 => pair(Arr, Nat),
            68..=70 => pair(Arr, Arr),
            71..=74 => Crate,
            75..=79 => Shape,
            80..=83 => list(Arr),
            84..=86 => Gen(Rc::new(Arr)),
            87..=88 => Chain,
            89..=91 => Nested,
            92 => Index,
            93..=95 => Own,
            96 => opt(Ty::Box),
            _ => Nat,
        }
    }

    // ------------------------------------------------------- variables

    /// The parts of a value of type `ty` that dots reach, with the dots.
    fn parts(ty: &Ty) -> Vec<(&'static str, Ty)> {
        match ty {
            Ty::Box => vec![(".arr", Arr), (".tag", Nat)],
            Duo => vec![(".left", Arr), (".right", Arr)],
            Crate => vec![
                (".box", Ty::Box),
                (".box.arr", Arr),
                (".box.tag", Nat),
                (".spare", opt(Arr)),
            ],
            Own => vec![(".data", Arr), (".other", Arr), (".count", Nat)],
            Pair(a, b) => vec![(".fst", (**a).clone()), (".snd", (**b).clone())],
            Gen(t) => vec![(".item", (**t).clone()), (".extra", Nat)],
            Par(t) => vec![(".item", (**t).clone()), (".more", Arr)],
            Sure => vec![(".arr", Arr)],
            _ => Vec::new(),
        }
    }

    /// A variable, or a part of one, of type `ty`.
    fn variable(&mut self, ty: &Ty, scope: &mut Scope) -> Option<Node> {
        let mut found = Vec::new();
        for (i, l) in scope.iter().enumerate() {
            if l.gone && *ty != Var {
                continue;
            }
            if l.ty == *ty {
                found.push((i, ""));
            }
            for (dots, part) in Self::parts(&l.ty) {
                if part == *ty {
                    found.push((i, dots));
                }
            }
        }
        if found.is_empty() {
            return None;
        }
        let (i, dots) = *self.rng.pick(&found);
        if !matches!(ty, Nat | Fun(..)) && !self.rng.chance(self.keep) {
            scope[i].gone = true;
        }
        Some(text(ty.clone(), format!("{}{dots}", scope[i].name)))
    }

    // ----------------------------------------------------- expressions

    fn many(&mut self, tys: &[Ty], scope: &mut Scope, depth: usize) -> Vec<Node> {
        tys.iter().map(|t| self.make(t, scope, depth)).collect()
    }

    /// The least expression of type `ty`: a variable if there is one.
    fn leaf(&mut self, ty: &Ty, scope: &mut Scope) -> Node {
        if let Some(v) = self.variable(ty, scope) {
            return v;
        }
        self.build(ty, scope, 0)
    }

    /// An expression of type `ty` that builds it.
    fn build(&mut self, ty: &Ty, scope: &mut Scope, depth: usize) -> Node {
        let d = depth.saturating_sub(1);
        let own = own_name(&self.prefix);
        let n = self.rng.below(5);
        match ty {
            Nat => {
                if depth > 0 {
                    self.number(scope, depth)
                } else {
                    text(Nat, n.to_string())
                }
            }
            Arr => {
                if depth > 0 {
                    self.array(scope, depth)
                } else if n == 0 {
                    // One every use shares.
                    text(Arr, "shared")
                } else {
                    text(Arr, "(Array.replicate 2 0)")
                }
            }
            Nested => {
                let k = 1 + self.rng.below(2);
                let subs = self.many(&vec![Arr; k], scope, d);
                node(Nested, ["([@].toArray)", "([@, @].toArray)"][k - 1], subs)
            }
            Ty::Box => {
                let subs = self.many(&[Arr, Nat], scope, d);
                node(Ty::Box, "({ arr = @, tag = @ }: Box)", subs)
            }
            Duo => {
                let subs = self.many(&[Arr, Arr], scope, d);
                node(Duo, "({ left = @, right = @ }: Duo)", subs)
            }
            Crate => {
                let subs = self.many(&[Ty::Box, opt(Arr)], scope, d);
                node(Crate, "({ box = @, spare = @ }: Crate)", subs)
            }
            Own => {
                let subs = self.many(&[Arr, Arr, Nat], scope, d);
                let format = format!("({{ data = @, other = @, count = @ }}: {own})");
                node(Own, &format, subs)
            }
            Shape => match self.rng.below(5) {
                0 | 1 => node(Shape, "(One @)", self.many(&[Arr], scope, d)),
                2 | 3 => node(Shape, "(Two @ @)", self.many(&[Arr, Arr], scope, d)),
                _ => text(Shape, "Zilch"),
            },
            Chain => {
                if self.rng.chance(60) || depth == 0 {
                    node(Chain, "(Link @ End)", self.many(&[Arr], scope, d))
                } else {
                    node(Chain, "(Link @ @)", self.many(&[Arr, Chain], scope, d))
                }
            }
            Index => node(Index, "(ICons @ INil)", self.many(&[Arr], scope, d)),
            Var => (self.variable(&Var, scope))
                .expect("a polymorphic definition has a value of its type parameter"),
            Opt(t) => {
                if self.rng.chance(12) {
                    text(ty.clone(), format!("(None: {})", ty.text(&own)))
                } else {
                    node(ty.clone(), "(Some @)", vec![self.make(t, scope, d)])
                }
            }
            List(t) => {
                if self.rng.chance(50) {
                    node(ty.clone(), "[@]", vec![self.make(t, scope, d)])
                } else {
                    let two = [(**t).clone(), (**t).clone()];
                    node(ty.clone(), "[@, @]", self.many(&two, scope, d))
                }
            }
            Pair(a, b) => {
                let two = [(**a).clone(), (**b).clone()];
                node(ty.clone(), "(@, @)", self.many(&two, scope, d))
            }
            Gen(t) => {
                let subs = self.many(&[(**t).clone(), Nat], scope, d);
                let format = format!("({{ item = @, extra = @ }}: {})", ty.text(&own));
                node(ty.clone(), &format, subs)
            }
            Par(t) => {
                let subs = self.many(&[(**t).clone(), Arr], scope, d);
                let format = format!("({{ item = @, more = @ }}: {})", ty.text(&own));
                node(ty.clone(), &format, subs)
            }
            Sure => {
                let subs = self.many(&[Arr], scope, d);
                node(Sure, "({ sure = byComputing, arr = @ }: Sure)", subs)
            }
            Fun(args, ret) => self.lambda(args, ret, scope, d),
        }
    }

    fn number(&mut self, scope: &mut Scope, depth: usize) -> Node {
        let d = depth - 1;
        match self.rng.below(100) {
            0..=9 => text(Nat, self.rng.below(6).to_string()),
            10..=44 => node(Nat, "(@ + @)", self.many(&[Nat, Nat], scope, d)),
            45..=74 => node(Nat, "(@).size", self.many(&[Arr], scope, d)),
            75..=84 => node(Nat, "((@).getOr 0 @)", self.many(&[Arr, Nat], scope, d)),
            85..=88 => node(Nat, "(@).length", self.many(&[list(Arr)], scope, d)),
            89..=91 => node(Nat, "(@).size", self.many(&[Nested], scope, d)),
            92 if self.rng.chance(20 * UNTIMED) => node(
                Nat,
                "(let o: Ops := { change = @, read = (.size) }; o.read (o.change @))",
                vec![
                    self.function(&[Arr], &Arr, scope, d),
                    self.make(&Arr, scope, d),
                ],
            ),
            _ => {
                let t = [Arr, Ty::Box, Own, Gen(Rc::new(Arr))][self.rng.below(4)].clone();
                node(Nat, "(Bump.weigh @)", vec![self.make(&t, scope, d)])
            }
        }
    }

    /// A number to put in an array or name a place in one.
    fn item(&mut self, scope: &mut Scope, depth: usize) -> Node {
        if depth > 0 && self.rng.chance(20) {
            self.make(&Nat, scope, depth.min(2) - 1)
        } else {
            text(Nat, self.rng.below(3).to_string())
        }
    }

    fn array(&mut self, scope: &mut Scope, depth: usize) -> Node {
        let d = depth - 1;
        let sub = self.make(&Arr, scope, d);
        match self.rng.below(100) {
            0..=44 => {
                let i = self.rng.below(3);
                let v = self.item(scope, d);
                node(Arr, &format!("((@).set {i} @)"), vec![sub, v])
            }
            45..=62 => {
                let v = self.item(scope, d);
                node(Arr, "((@).push @)", vec![sub, v])
            }
            63..=71 => {
                let mut then = scope.clone();
                let rest = self.bind(&mut then, &Arr);
                let last = self.fresh("x");
                self.add(&mut then, &last, &Nat);
                let some = self.make(&Arr, &mut then, d);
                let none = self.leaf(&Arr, scope);
                let format =
                    format!("(match (@).pop with | Some ({rest}, {last}) => @ | None => @)");
                node(Arr, &format, vec![sub, some, none])
            }
            72..=76 => node(Arr, "((@).modify 0 (n => n + 1))", vec![sub]),
            77..=80 => node(Arr, "((@).swap 0 1)", vec![sub]),
            81..=82 => node(Arr, "((@).copy)", vec![sub]),
            83 => node(Arr, "((@).toList.toArray)", vec![sub]),
            84..=88 => {
                let outer = self.make(&Nested, scope, d);
                node(Arr, "((@).getOr 0 @)", vec![outer, sub])
            }
            89 => node(
                Arr,
                "(match (Map.fromList [(1, @)]).get 1 with | Some m => m.set 0 1 | None => Array.replicate 2 0)",
                vec![sub],
            ),
            90 if self.rng.chance(20 * UNTIMED) => node(
                Arr,
                "(State.exec @ (() => State.put ((State.get ()).set 0 1)))",
                vec![sub],
            ),
            91..=94 => node(Arr, "(Bump.bumpTwice @)", vec![sub]),
            _ => node(Arr, "(Bump.bump @)", vec![sub]),
        }
    }

    /// Any expression of type `ty`, at most `depth` deep.
    fn make(&mut self, ty: &Ty, scope: &mut Scope, depth: usize) -> Node {
        if let Fun(args, ret) = ty {
            return self.function(args, ret, scope, depth);
        }
        self.budget -= 1;
        if depth == 0 || self.budget < 0 {
            return self.leaf(ty, scope);
        }
        let d = depth - 1;
        if self.rng.chance(6)
            && let Some(aimed) = self.aimed(ty, scope, d)
        {
            return aimed;
        }
        // Changes of arrays are what it is all for.
        if *ty == Arr && self.rng.chance(30) {
            return self.array(scope, depth);
        }
        match self.rng.below(100) {
            0..=15 => self.leaf(ty, scope),
            16..=29 => self.let_in(ty, scope, d),
            30..=35 => {
                let c = self.condition(scope, d);
                let mut other = scope.clone();
                let then = self.make(ty, scope, d);
                let or = self.make(ty, &mut other, d);
                node(ty.clone(), "(if @ then @ else @)", vec![c, then, or])
            }
            36..=49 => self.match_on(ty, scope, d),
            50..=67 => match self.call(ty, scope, d) {
                Some(n) => n,
                None => self.build(ty, scope, depth),
            },
            68..=72 => {
                let from = if self.rng.chance(60) {
                    ty.clone()
                } else {
                    self.a_type()
                };
                let x = self.make(&from, scope, d);
                let f = self.function(&[from], ty, scope, d);
                let format = if self.rng.chance(85) {
                    // `x |> g a` is `g x a`, brackets or not.
                    if f.partly_applied() {
                        return node(ty.clone(), "(@ @)", vec![f, x]);
                    }
                    "(@ |> @)"
                } else {
                    // The function composed with another, applied.
                    let g = self.function(from_ref(ty), ty, scope, d);
                    let format = *self.rng.pick(&["((@ >> @) @)", "((@ << @) @)"]);
                    let two = if format.contains(">>") {
                        vec![f, g, x]
                    } else {
                        vec![g, f, x]
                    };
                    return node(ty.clone(), format, two);
                };
                node(ty.clone(), format, vec![x, f])
            }
            73..=78 => {
                let start = self.make(ty, scope, d);
                let left = self.rng.chance(75);
                let tys = if left {
                    vec![ty.clone(), Nat]
                } else {
                    vec![Nat, ty.clone()]
                };
                let step = self.function(&tys, ty, scope, d);
                let format = if left {
                    "([0, 1].foldLeft @ @)"
                } else {
                    "([0, 1].foldRight @ @)"
                };
                node(ty.clone(), format, vec![start, step])
            }
            79..=83 if self.fails && self.may_fail => match self.rng.below(2) {
                0 => {
                    let c = self.condition(scope, d);
                    let e = self.make(ty, scope, d);
                    node(ty.clone(), "(Fail.ensure (@) \"no\"; @)", vec![c, e])
                }
                _ => {
                    let o = self.make(&opt(ty.clone()), scope, d);
                    node(ty.clone(), "((@).orFail \"no\")", vec![o])
                }
            },
            79..=90 => match self.special(ty, scope, d) {
                Some(n) => n,
                None => self.build(ty, scope, depth),
            },
            _ => self.build(ty, scope, depth),
        }
    }

    /// Ways to make a `ty` that only some types have.
    fn special(&mut self, ty: &Ty, scope: &mut Scope, d: usize) -> Option<Node> {
        Some(match ty {
            // A record with a field replaced.
            Ty::Box | Duo | Own | Crate | Gen(_) | Par(_) | Sure => {
                // A chain of updates, or one of a new record or a call's.
                let record = if d > 0 && self.rng.chance(35) {
                    self.special(ty, scope, d - 1)?
                } else if d > 0 && self.rng.chance(20) {
                    self.make(ty, scope, d - 1)
                } else {
                    self.variable(ty, scope)?
                };
                let fields: Vec<(&str, Ty)> = (Self::parts(ty).into_iter())
                    .filter(|(dots, _)| dots.matches('.').count() == 1)
                    .collect();
                let (dots, field) = self.rng.pick(&fields).clone();
                let value = self.make(&field, scope, d);
                let format = format!("{{ @ | {} = @ }}", &dots[1..]);
                let made = node(ty.clone(), &format, vec![record, value]);
                if ty.bumps() && self.rng.chance(30) {
                    let method = *self.rng.pick(&["Bump.bump", "Bump.bumpTwice", "bumpAny"]);
                    node(ty.clone(), &format!("({method} @)"), vec![made])
                } else {
                    made
                }
            }
            Opt(t) | List(t) => {
                let from = if self.rng.chance(60) {
                    (**t).clone()
                } else {
                    Arr
                };
                let of = match ty {
                    Opt(_) => opt(from.clone()),
                    _ => list(from.clone()),
                };
                if **t == Arr && matches!(ty, Opt(_)) && self.rng.chance(30) {
                    let outer = self.make(&Nested, scope, d);
                    return Some(node(ty.clone(), "((@).get 0)", vec![outer]));
                }
                if self.rng.chance(45) {
                    return Some(self.stepped(ty, t, &from, scope, d));
                }
                let xs = self.make(&of, scope, d);
                let f = self.function(&[from], t, scope, d);
                node(ty.clone(), "((@).map @)", vec![xs, f])
            }
            Nested => {
                let outer = self.make(&Nested, scope, d);
                match self.rng.below(3) {
                    0 => {
                        let a = self.make(&Arr, scope, d);
                        node(Nested, "((@).set 0 @)", vec![outer, a])
                    }
                    1 => {
                        let a = self.make(&Arr, scope, d);
                        node(Nested, "((@).push @)", vec![outer, a])
                    }
                    _ => {
                        let f = self.function(&[Arr], &Arr, scope, d);
                        node(Nested, "((@).modify 0 @)", vec![outer, f])
                    }
                }
            }
            Var if self.bumps => {
                let x = self.make(&Var, scope, d);
                node(Var, "(Bump.bump @)", vec![x])
            }
            Pair(a, b) if **b == Nat && a.bumps() => {
                let x = self.make(a, scope, d);
                node(ty.clone(), "(bumpAndWeigh @)", vec![x])
            }
            _ => return None,
        })
    }

    /// An option or list of `t`s made by a step for each `from` of another:
    /// a `let x <- e`, a comprehension, an item with a condition, or the
    /// library's `flatMap` and `filterMap`.
    fn stepped(&mut self, ty: &Ty, t: &Ty, from: &Ty, scope: &mut Scope, d: usize) -> Node {
        let mut inner = scope.clone();
        if let Opt(_) = ty {
            let xs = self.make(&opt(from.clone()), scope, d);
            return if self.rng.chance(50) {
                let x = self.bind(&mut inner, from);
                let then = self.make(ty, &mut inner, d);
                node(ty.clone(), &format!("(let {x} <- @; @)"), vec![xs, then])
            } else {
                let f = self.function(from_ref(from), ty, scope, d);
                node(ty.clone(), "((@).flatMap @)", vec![xs, f])
            };
        }
        match self.rng.below(4) {
            0 => {
                let first = self.make(t, scope, d);
                let c = self.condition(scope, d);
                let then = self.make(t, scope, d);
                node(ty.clone(), "[@, if @ => @]", vec![first, c, then])
            }
            1 => {
                let xs = self.make(&list(from.clone()), scope, d);
                let x = self.bind(&mut inner, from);
                let each = self.make(t, &mut inner, d);
                node(ty.clone(), &format!("[for {x} in @ => @]"), vec![xs, each])
            }
            2 => {
                let xs = self.make(&list(from.clone()), scope, d);
                let f = self.function(from_ref(from), &opt(t.clone()), scope, d);
                node(ty.clone(), "((@).filterMap @)", vec![xs, f])
            }
            _ => {
                let xs = self.make(&list(from.clone()), scope, d);
                let f = self.function(from_ref(from), ty, scope, d);
                node(ty.clone(), "((@).flatMap @)", vec![xs, f])
            }
        }
    }

    fn condition(&mut self, scope: &mut Scope, d: usize) -> Node {
        let n = self.make(&Nat, scope, d.min(2));
        let k = self.rng.below(5);
        let op = *self.rng.pick(&[">", ">", "=="]);
        node(Var, &format!("@ {op} {k}"), vec![n])
    }

    fn let_in(&mut self, ty: &Ty, scope: &mut Scope, d: usize) -> Node {
        let of = self.a_type();
        let own = own_name(&self.prefix);
        let value = self.make(&of, scope, d);
        let mut inner = scope.clone();
        let pattern = if self.rng.chance(35) {
            self.record_pattern(&of, &mut inner)
        } else {
            None
        };
        // A record's pattern needs its type known.
        let mut typed = "@".to_string();
        let pattern = match pattern {
            Some(p) => {
                typed = format!("(@: {})", of.text(&own));
                p
            }
            None => {
                let name = self.bind(&mut inner, &of);
                if self.rng.chance(50) {
                    format!("{name}: {}", of.text(&own))
                } else {
                    name
                }
            }
        };
        let body = self.make(ty, &mut inner, d);
        node(
            ty.clone(),
            &format!("(let {pattern} := {typed}; @)"),
            vec![value, body],
        )
    }

    /// A pattern that takes a value of type `ty` with one shape apart.
    fn record_pattern(&mut self, ty: &Ty, scope: &mut Scope) -> Option<String> {
        Some(match ty {
            Pair(a, b) => {
                let (x, y) = (self.fresh("p"), self.fresh("p"));
                self.add(scope, &x, a);
                self.add(scope, &y, b);
                format!("({x}, {y})")
            }
            Ty::Box | Duo | Own => {
                let fields = Self::parts(ty);
                let mut named = Vec::new();
                for (dots, t) in fields {
                    let x = self.fresh("p");
                    self.add(scope, &x, &t);
                    named.push(format!("{} = {x}", &dots[1..]));
                }
                format!("{{ {} }}", named.join(", "))
            }
            _ => return None,
        })
    }

    fn add(&mut self, scope: &mut Scope, name: &str, ty: &Ty) {
        scope.push(Local {
            name: name.to_string(),
            ty: ty.clone(),
            gone: false,
        });
    }

    fn match_on(&mut self, ty: &Ty, scope: &mut Scope, d: usize) -> Node {
        let of = match self.rng.below(15) {
            12 => opt(Ty::Box),
            13 => Crate,
            14 => Sure,
            0..=2 => opt(Arr),
            3 => opt(pair(Arr, Nat)),
            4 => pair(Arr, Nat),
            5 => pair(Arr, Arr),
            6 => Shape,
            7 => list(Arr),
            8 => Chain,
            9 => Duo,
            10 => Index,
            _ => Ty::Box,
        };
        let on = if of == opt(pair(Arr, Nat)) {
            let a = self.make(&Arr, scope, d);
            node(of.clone(), "(@).pop", vec![a])
        } else if matches!(of, Duo | Ty::Box | Crate | Sure) {
            let value = self.make(&of, scope, d);
            let format = format!("(@: {})", of.text(&own_name(&self.prefix)));
            node(of.clone(), &format, vec![value])
        } else {
            self.make(&of, scope, d)
        };
        let two = of == opt(Arr) && self.rng.chance(25);
        let other = two.then(|| self.make(&Arr, scope, d));
        let t = ty.clone();
        // Each arm in its own scope: a pattern, and what it binds.
        let arm = |this: &mut Self, pattern: &str, binds: &[Ty]| {
            let mut inner = scope.clone();
            let mut pattern = pattern.to_string();
            for b in binds {
                let name = this.fresh("m");
                this.add(&mut inner, &name, b);
                pattern = pattern.replacen('_', &name, 1);
            }
            (pattern, this.make(ty, &mut inner, d))
        };
        // Two values matched at once.
        if let Some(other) = other {
            let (some, body) = arm(self, "_, Some _", &[Arr, Arr]);
            let (none, last) = arm(self, "_, None", &[Arr]);
            let format = format!("(match @, @ with | {some} => @ | {none} => @)");
            return node(t, &format, vec![other, on, body, last]);
        }
        let arms = match &of {
            Crate => {
                let nested = "{ box = { arr = _, tag = _ }, spare = _ }";
                vec![arm(self, nested, &[Arr, Nat, opt(Arr)])]
            }
            Sure => vec![arm(self, "{ sure = same, arr = _ }", &[Arr])],
            Opt(inner) if **inner == Ty::Box => vec![
                arm(self, "Some { arr = _, tag = _ }", &[Arr, Nat]),
                arm(self, "None", &[]),
            ],
            List(_) if self.rng.chance(40) => {
                vec![arm(self, "[_, _]", &[Arr, Arr]), arm(self, "other", &[])]
            }
            Opt(inner) => match &**inner {
                Pair(..) => vec![
                    arm(self, "Some (_, _)", &[Arr, Nat]),
                    arm(self, "None", &[]),
                ],
                _ => vec![arm(self, "Some _", &[Arr]), arm(self, "None", &[])],
            },
            Pair(_, b) => vec![arm(self, "(_, _)", &[Arr, (**b).clone()])],
            Shape => vec![
                arm(self, "One _", &[Arr]),
                arm(self, "Two _ _", &[Arr, Arr]),
                arm(self, "Zilch", &[]),
            ],
            List(_) => vec![
                arm(self, "[]", &[]),
                arm(self, "[_, .._]", &[Arr, list(Arr)]),
            ],
            Chain => vec![arm(self, "End", &[]), arm(self, "Link _ _", &[Arr, Chain])],
            Duo => vec![arm(self, "{ left = _, right = _ }", &[Arr, Arr])],
            Index => {
                let (pattern, body) = arm(self, "ICons _ rest", &[Arr]);
                vec![(pattern, body)]
            }
            _ => vec![arm(self, "{ arr = _, tag = _ }", &[Arr, Nat])],
        };
        // Sometimes with a proof of which arm it is.
        let known = if self.rng.chance(12) { "why: " } else { "" };
        let mut format = format!("(match {known}@ with");
        let mut subs = vec![on];
        for (pattern, body) in arms {
            let _ = write!(format, " | {pattern} => @");
            subs.push(body);
        }
        format.push(')');
        node(t, &format, subs)
    }

    // ------------------------------------------------------------ calls

    /// A call that gives a `ty`, of a definition or of a local function.
    fn call(&mut self, ty: &Ty, scope: &mut Scope, d: usize) -> Option<Node> {
        let locals: Vec<(String, Vec<Ty>)> = (scope.iter())
            .filter_map(|l| match &l.ty {
                Fun(args, ret) if **ret == *ty => Some((l.name.clone(), args.clone())),
                _ => None,
            })
            .collect();
        if !locals.is_empty() && self.rng.chance(60) {
            let (name, args) = self.rng.pick(&locals).clone();
            let format = format!("({name}{})", " @".repeat(args.len()));
            return Some(node(ty.clone(), &format, self.many(&args, scope, d)));
        }
        let found: Vec<(usize, Option<Ty>)> = (self.sigs.iter().enumerate())
            .filter(|(_, s)| s.calls > 0 && (self.may_fail || !s.fails))
            .filter_map(|(i, s)| Some((i, s.ret.matching(ty)?)))
            .filter(|(i, at)| self.sigs[*i].fits(at))
            .collect();
        // The program's own definitions more than the prelude's.
        let own: Vec<_> = (found.iter())
            .filter(|(i, _)| self.sigs[*i].name.starts_with('g'))
            .cloned()
            .collect();
        let found = if !own.is_empty() && self.rng.chance(65) {
            own
        } else {
            found
        };
        if found.is_empty() {
            return None;
        }
        let (i, at) = self.rng.pick(&found).clone();
        Some(self.call_of(i, &at.unwrap_or(Arr), ty, scope, d))
    }

    /// A call of definition `i` on all its arguments, its type parameter
    /// `at`.
    fn call_of(&mut self, i: usize, at: &Ty, ty: &Ty, scope: &mut Scope, d: usize) -> Node {
        if self.sigs[i].calls != usize::MAX {
            self.sigs[i].calls -= 1;
        }
        let sig = self.sigs[i].clone();
        let mut format = format!("({}", sig.name);
        let mut subs = Vec::new();
        for p in &sig.params {
            match &p.mode {
                Mode::Fixed(t) => {
                    let _ = write!(format, " {t}");
                    continue;
                }
                Mode::Fuel(most) => {
                    let _ = write!(format, " {}", self.rng.below(most + 1));
                    continue;
                }
                Mode::Default if self.rng.chance(50) => continue,
                // Always by name, as the language has it.
                Mode::Default => {
                    let _ = write!(format, " ({} := @)", p.name);
                }
                Mode::Any => format.push_str(" @"),
            }
            let was = std::mem::replace(&mut self.may_fail, false);
            let ty = p.ty.at(at);
            // Often a new record, option or list of what is in scope.
            subs.push(if !matches!(ty, Nat | Arr | Var) && self.rng.chance(40) {
                self.build(&ty, scope, d.min(1))
            } else {
                self.make(&ty, scope, d)
            });
            self.may_fail = was;
        }
        format.push(')');
        node(ty.clone(), &format, subs)
    }

    // -------------------------------------------------------- functions

    fn lambda(&mut self, args: &[Ty], ret: &Ty, scope: &mut Scope, d: usize) -> Node {
        let own = own_name(&self.prefix);
        let mut inner = scope.clone();
        let mut format = "(".to_string();
        for a in args {
            let name = self.bind(&mut inner, a);
            let _ = write!(format, "({name}: {}) => ", a.text(&own));
        }
        let was = std::mem::replace(&mut self.may_fail, false);
        let body = self.make(ret, &mut inner, d);
        self.may_fail = was;
        format.push_str("@)");
        node(fun(args.to_vec(), ret.clone()), &format, vec![body])
    }

    /// A function from `args` to `ret`, as a value: a lambda, a named
    /// definition, one given some of its arguments, a composition.
    fn function(&mut self, args: &[Ty], ret: &Ty, scope: &mut Scope, d: usize) -> Node {
        self.budget -= 1;
        let ty = fun(args.to_vec(), ret.clone());
        let named = |mut n: Node| {
            n.named = true;
            n
        };
        for _ in 0..3 {
            match self.rng.below(100) {
                0..=24 => return self.lambda(args, ret, scope, d),
                25..=39 => {
                    if let Some(v) = self.variable(&ty, scope) {
                        return named(v);
                    }
                }
                40..=74 => {
                    // A definition whose last parameters are `args`.
                    let mut found = Vec::new();
                    for (i, s) in self.sigs.iter().enumerate() {
                        // As a value, one with defaults is a function of
                        // its other parameters.
                        let given = s.given();
                        if s.fails || s.calls != usize::MAX || given < args.len() {
                            continue;
                        }
                        let Some(at) = s.ret.matching(ret).filter(|at| s.fits(at)) else {
                            continue;
                        };
                        let at = at.unwrap_or(Arr);
                        let first = given - args.len();
                        let fits = (s.params[first..given].iter().zip(args))
                            .all(|(p, a)| p.ty.at(&at) == *a);
                        // One given some of its arguments can't leave out
                        // its defaults.
                        if fits && (first == 0 || given == s.params.len()) {
                            found.push((i, at, first));
                        }
                    }
                    if found.is_empty() {
                        continue;
                    }
                    let (i, at, first) = self.rng.pick(&found).clone();
                    let sig = self.sigs[i].clone();
                    if first == 0 {
                        return named(text(ty, sig.name));
                    }
                    let mut format = format!("({}", sig.name);
                    let mut subs = Vec::new();
                    for p in &sig.params[..first] {
                        match &p.mode {
                            Mode::Fixed(t) => {
                                let _ = write!(format, " {t}");
                            }
                            Mode::Fuel(most) => {
                                let _ = write!(format, " {}", self.rng.below(most + 1));
                            }
                            _ => {
                                format.push_str(" @");
                                subs.push(self.make(&p.ty.at(&at), scope, d.min(1)));
                            }
                        }
                    }
                    format.push(')');
                    return named(node(ty, &format, subs));
                }
                75..=82 if args.len() == 1 && d > 0 => {
                    let middle = if self.rng.chance(70) {
                        ret.clone()
                    } else {
                        Arr
                    };
                    let first = self.function(args, &middle, scope, d - 1);
                    let then = self.function(&[middle], ret, scope, d - 1);
                    return named(if self.rng.chance(50) {
                        node(ty, "(@ >> @)", vec![first, then])
                    } else {
                        node(ty, "(@ << @)", vec![then, first])
                    });
                }
                83..=92 if args == [Arr] => match ret {
                    Arr => {
                        let i = self.rng.below(2);
                        let s = *self.rng.pick(&["(.set I 1)", "(.push I)", "(.swap I 1)"]);
                        return text(ty, s.replace('I', &i.to_string()));
                    }
                    Nat => return text(ty, "(.size)"),
                    _ => {}
                },
                93..=95 if args.len() == 1 && args[0] == *ret && matches!(ret, Arr | Ty::Box) => {
                    return named(text(
                        ty,
                        *self.rng.pick(&["Bump.bump", "Bump.bumpTwice", "bumpAny"]),
                    ));
                }
                _ => {}
            }
        }
        self.lambda(args, ret, scope, d)
    }

    // ------------------------------------------------------ definitions

    fn params(&mut self, some: &[Ty], poly: bool) -> Vec<Param> {
        let mut params: Vec<Param> = Vec::new();
        for ty in some {
            params.push(Param {
                name: self.fresh("a"),
                ty: ty.clone(),
                mode: Mode::Any,
            });
        }
        // A function as a parameter, first or last.
        if self.rng.chance(35) {
            let on = if poly {
                Var
            } else {
                some.iter()
                    .find(|t| !matches!(t, Nat))
                    .cloned()
                    .unwrap_or(Arr)
            };
            let ret = if self.rng.chance(75) { on.clone() } else { Nat };
            let p = Param {
                name: self.fresh("f"),
                ty: fun(vec![on], ret),
                mode: Mode::Any,
            };
            if self.rng.chance(70) {
                params.insert(0, p);
            } else {
                params.push(p);
            }
        }
        params
    }

    fn header(&self, name: &str, params: &[Param], ret: &Ty, fails: bool) -> String {
        let own = own_name(&self.prefix);
        let mut out = format!("def {name}");
        if params.iter().any(|p| p.ty.has_var()) || ret.has_var() {
            out.push_str(" [t: Type]");
            if self.bumps {
                out.push_str(" [auto inner: Bump t]");
            }
        }
        for p in params {
            let _ = write!(out, " ({}: {}", p.name, p.ty.text(&own));
            if let Mode::Default = p.mode {
                out.push_str(" := 1");
            }
            out.push(')');
        }
        let row = if fails { "{Fail} " } else { "" };
        let _ = write!(out, ": {row}{} :=\n  ", ret.text(&own));
        out
    }

    fn scope_of(params: &[Param]) -> Scope {
        (params.iter())
            .map(|p| Local {
                name: p.name.clone(),
                ty: p.ty.clone(),
                gone: false,
            })
            .collect()
    }

    /// Adds `def name params: ret := body`.
    fn define(&mut self, name: &str, params: &[Param], ret: &Ty, fails: bool, body: Node) {
        let header = self.header(name, params, ret, fails);
        assert!(!header.contains('@'), "{header}");
        self.defs.push(Def {
            name: name.to_string(),
            body: node(Var, &format!("{header}@"), vec![body]),
        });
    }

    fn sig(&mut self, name: &str, params: &[Param], ret: &Ty, fails: bool) {
        self.sigs.push(Sig {
            name: name.to_string(),
            params: params.to_vec(),
            ret: ret.clone(),
            fails,
            calls: usize::MAX,
            bumps: self.bumps,
        });
    }

    /// A definition's name: `g`, a number, then the program's prefix with
    /// an end, so that no name starts another.
    fn def_name(&mut self) -> String {
        self.names += 1;
        format!("g{}{}'", self.names, self.prefix)
    }

    fn plain(&mut self) {
        let poly = self.rng.chance(15);
        let mut tys = vec![if poly { Var } else { self.a_type() }];
        if self.rng.chance(50) {
            tys.push(if poly && self.rng.chance(50) {
                Var
            } else {
                self.a_type()
            });
        }
        let mut params = self.params(&tys, poly);
        if self.rng.chance(20) {
            params.push(Param {
                name: self.fresh("d"),
                ty: Nat,
                mode: Mode::Default,
            });
        }
        let ret = if poly {
            match self.rng.below(4) {
                0 => pair(Var, Var),
                1 => opt(Var),
                _ => Var,
            }
        } else if self.rng.chance(45) {
            tys[0].clone()
        } else {
            self.a_type()
        };
        let fails = self.fails && !poly && self.rng.chance(50);
        self.budget = 14;
        self.may_fail = fails;
        self.bumps = poly && self.rng.chance(50);
        let mut scope = Self::scope_of(&params);
        let body = self.make(&ret, &mut scope, 3);
        self.may_fail = false;
        let name = self.def_name();
        self.define(&name, &params, &ret, fails, body);
        self.sig(&name, &params, &ret, fails);
        self.bumps = false;
    }

    /// A definition that calls itself by a measure it says, not by the shape
    /// of its argument.
    fn measured(&mut self) {
        let mut tys = vec![self.a_type()];
        if self.rng.chance(60) {
            tys.push(self.a_type());
        }
        let params = self.params(&tys, false);
        let ret = if self.rng.chance(60) {
            tys[0].clone()
        } else {
            self.a_type()
        };
        let name = self.def_name();
        let mut all = vec![Param {
            name: "n".into(),
            ty: Nat,
            mode: Mode::Fixed("(n / 2)".into()),
        }];
        all.extend(params.iter().cloned());
        self.budget = 10;
        let mut scope = Self::scope_of(&params);
        let base = self.make(&ret, &mut scope.clone(), 2);
        let known = self.sigs.len();
        self.sig(&name, &all, &ret, false);
        let step = self.hand_on(known, &params, &ret, &mut scope, false);
        self.sigs.truncate(known);
        all[0].mode = Mode::Any;
        let header = self.header(&name, &all, &ret, false);
        let header = header.replacen(" :=\n", " decreasing n :=\n", 1);
        self.defs.push(Def {
            name: name.clone(),
            body: node(
                Var,
                &format!("{header}if n == 0 then @ else @"),
                vec![base, step],
            ),
        });
        all[0].mode = Mode::Fuel(9);
        self.sig(&name, &all, &ret, false);
    }

    /// `def g: A → B := e`, or `def g (i: Nat): A → B := e`: a definition
    /// that gives a function.
    fn eta_reduced(&mut self) {
        let from = self.a_type();
        let ret = if self.rng.chance(70) {
            from.clone()
        } else {
            self.a_type()
        };
        self.budget = 8;
        let params = if self.rng.chance(40) {
            vec![Param {
                name: self.fresh("a"),
                ty: Nat,
                mode: Mode::Any,
            }]
        } else {
            Vec::new()
        };
        let mut scope = Self::scope_of(&params);
        let body = self.function(from_ref(&from), &ret, &mut scope, 2);
        let name = self.def_name();
        let ty = fun(vec![from.clone()], ret.clone());
        self.define(&name, &params, &ty, false, body);
        let mut all = params;
        all.push(Param {
            name: self.fresh("a"),
            ty: from,
            mode: Mode::Any,
        });
        self.sig(&name, &all, &ret, false);
    }

    /// Functions that count down a first argument and call each other in a
    /// ring (or one that calls itself), an array handed on.
    fn ring(&mut self) {
        let long = [1, 1, 1, 2, 3, 5, 9, 11, 14][self.rng.below(9)];
        // The length is drawn the same whatever the longest allowed, and
        // each function has a generator of its own, so that a program with
        // its rings cut short is otherwise the same.
        let length = self.length(long);
        let mut tys = vec![self.a_type()];
        for _ in 0..self.rng.below(3) {
            tys.push(self.a_type());
        }
        // An array beside something else that may hold it.
        if self.rng.chance(40) {
            tys = vec![
                Arr,
                [Arr, Ty::Box, Duo, opt(Arr), Own][self.rng.below(5)].clone(),
            ];
        }
        let params = self.params(&tys, false);
        let ret = if self.rng.chance(60) {
            tys[0].clone()
        } else {
            self.a_type()
        };
        let seeds: Vec<u64> = (0..long).map(|_| self.rng.next() | 1).collect();
        let names: Vec<String> = (0..long).map(|_| self.def_name()).collect();
        // Whether most of the functions only hand their arguments on.
        let hands_on = self.rng.chance(60);
        let only_first = self.rng.chance(40);
        let after = self.rng.clone();
        let known = self.sigs.len();
        for i in 0..length {
            self.rng = Rng(seeds[i]);
            self.budget = 10;
            let mut all = vec![Param {
                name: "k".into(),
                ty: Nat,
                mode: Mode::Fixed("j".into()),
            }];
            all.extend(params.iter().cloned());
            self.sigs.push(Sig {
                name: names[(i + 1) % length].clone(),
                params: all.clone(),
                ret: ret.clone(),
                fails: false,
                calls: 2,
                bumps: false,
            });
            let depth = if i == 0 || !hands_on { 2 } else { 1 };
            let mut scope = Self::scope_of(&params);
            // In some, no function reads what they hand on beside the first.
            let read = if only_first { 1 } else { params.len() };
            let base = self.make(&ret, &mut Self::scope_of(&params[..read]), depth);
            self.sigs[known].calls = 2;
            let step = if hands_on || self.rng.chance(60) {
                self.hand_on(known, &params, &ret, &mut scope, hands_on)
            } else {
                self.make(&ret, &mut scope, 2)
            };
            self.sigs.truncate(known);
            // A base that calls the ring has no smaller fuel to give.
            let base = if base_calls(&base, &names) {
                let mut scope = Self::scope_of(&params);
                self.leaf(&ret, &mut scope)
            } else {
                base
            };
            all[0].mode = Mode::Any;
            let body = node(
                ret.clone(),
                "match k with\n    | Zero => @\n    | Succ j => @",
                vec![base, step],
            );
            self.define(&names[i], &all, &ret, false, body);
        }
        self.rng = after;
        let mut all = vec![Param {
            name: "k".into(),
            ty: Nat,
            mode: Mode::Fuel(3),
        }];
        if long > 3 {
            all[0].mode = Mode::Fuel(long + 2);
        }
        all.extend(params);
        self.sig(&names[0], &all, &ret, false);
    }

    /// A call of definition `i` (the next of a ring or chain) with this
    /// one's own parameters, most of them as they are.
    fn hand_on(
        &mut self,
        i: usize,
        params: &[Param],
        ret: &Ty,
        scope: &mut Scope,
        bare: bool,
    ) -> Node {
        let sig = self.sigs[i].clone();
        let mut format = format!("({}", sig.name);
        let mut subs = Vec::new();
        if let Some(Mode::Fixed(t)) = sig.params.first().map(|p| &p.mode) {
            let _ = write!(format, " {t}");
        }
        for p in params {
            format.push_str(" @");
            subs.push(if self.rng.chance(if bare { 98 } else { 60 }) {
                text(p.ty.clone(), p.name.clone())
            } else {
                self.make(&p.ty, scope, 1)
            });
        }
        format.push(')');
        node(ret.clone(), &format, subs)
    }

    /// Functions each of which calls the one before.
    fn chain(&mut self) {
        let long = [2, 4, 9, 12, 20][self.rng.below(5)];
        let length = self.length(long);
        let mut tys = vec![self.a_type()];
        if self.rng.chance(40) {
            tys.push(self.a_type());
        }
        let params = self.params(&tys, false);
        let ret = if self.rng.chance(60) {
            tys[0].clone()
        } else {
            self.a_type()
        };
        let seeds: Vec<u64> = (0..long).map(|_| self.rng.next() | 1).collect();
        let names: Vec<String> = (0..long).map(|_| self.def_name()).collect();
        let after = self.rng.clone();
        let known = self.sigs.len();
        for i in 0..length {
            self.rng = Rng(seeds[i]);
            self.budget = 8;
            let mut scope = Self::scope_of(&params);
            let body = if i == 0 {
                self.make(&ret, &mut scope, 3)
            } else {
                self.hand_on(known, &params, &ret, &mut scope, true)
            };
            self.sigs.truncate(known);
            self.define(&names[i], &params, &ret, false, body);
            self.sig(&names[i], &params, &ret, false);
        }
        self.rng = after;
    }

    /// The program's own record, with an instance whose methods are its own.
    fn own_type(&mut self) {
        let own = own_name(&self.prefix);
        self.budget = 10;
        let mut scope = vec![Local {
            name: "s".into(),
            ty: Own,
            gone: false,
        }];
        let bump = self.build(&Own, &mut scope.clone(), 3);
        let bump = if self.rng.chance(50) {
            let a = self.make(&Arr, &mut scope.clone(), 2);
            node(Own, "{ s | data = @ }", vec![a])
        } else {
            bump
        };
        let weigh = self.make(&Nat, &mut scope, 2);
        let mut format = format!(
            "type {own} = {{ data: Array Nat, other: Array Nat, count: Nat }}\n\n\
             instance bump{own}: Bump {own} := {{ bump = (s: {own}) => @, weigh = (s: {own}) => @"
        );
        let mut subs = vec![bump, weigh];
        let mut scope = vec![Local {
            name: "s".into(),
            ty: Own,
            gone: false,
        }];
        let _ = write!(format, ", bumpTwice = (s: {own}) => @");
        subs.push(self.make(&Own, &mut scope, 2));
        if self.without.calling_methods {
            subs = vec![
                text(Own, "{ s | data = s.data.set 0 1 }"),
                text(Nat, "s.data.size"),
                text(Own, "{ s | other = (s.other.push 1).push s.data.size }"),
            ];
        }
        format.push_str(" }\n");
        self.defs.push(Def {
            name: own,
            body: node(Var, &format, subs),
        });
    }

    /// The program's own record with a type parameter, whose instance needs
    /// one of the parameter's.
    fn own_parametric_type(&mut self) {
        let par = own_name(&self.prefix).replace("Own", "Par");
        let ty = Par(Rc::new(Var));
        let scope = vec![Local {
            name: "s".into(),
            ty: ty.clone(),
            gone: false,
        }];
        self.bumps = true;
        self.budget = 10;
        let bump = self.make(&ty, &mut scope.clone(), 3);
        let weigh = self.make(&Nat, &mut scope.clone(), 2);
        let twice = self.make(&ty, &mut scope.clone(), 2);
        self.bumps = false;
        let mut subs = vec![bump, weigh, twice];
        if self.without.calling_methods {
            subs = vec![
                text(ty.clone(), "{ s | more = s.more.set 0 1 }"),
                text(Nat, "s.more.size"),
                text(ty, "{ s | more = (s.more.push 1).push 2 }"),
            ];
        }
        let format = format!(
            "type {par} (t: Type) = {{ item: t, more: Array Nat }}\n\n\
             instance bump{par} [t: Type] [auto inner: Bump t]: Bump ({par} t) := {{\n  \
             bump = (s: {par} t) => @,\n  weigh = (s: {par} t) => @,\n  \
             bumpTwice = (s: {par} t) => @\n}}\n"
        );
        self.defs.push(Def {
            name: par,
            body: node(Var, &format, subs),
        });
    }

    fn program(mut self) -> Program {
        self.own_type();
        self.own_parametric_type();
        for _ in 0..1 + self.rng.below(4) {
            match self.rng.below(100) {
                0..=31 => self.plain(),
                32..=39 => self.measured(),
                40..=49 => self.eta_reduced(),
                50..=56 => self.native_by_name(),
                57..=67 => self.callback_group(),
                68..=87 => self.ring(),
                _ => self.chain(),
            }
        }
        let mut tys = vec![if self.rng.chance(60) {
            Arr
        } else {
            self.root_type()
        }];
        if self.rng.chance(35) {
            tys.push(self.root_type());
        }
        let params: Vec<Param> = (tys.iter())
            .map(|ty| Param {
                name: self.fresh("a"),
                ty: ty.clone(),
                mode: Mode::Any,
            })
            .collect();
        self.budget = 22;
        self.may_fail = self.fails;
        let mut scope = Self::scope_of(&params);
        let d = self.rng.below(2);
        let first = if self.rng.chance(20) {
            self.changed_and_read(&mut scope, 2)
        } else {
            self.make(&Nat, &mut scope, 4)
        };
        let then = self.number(&mut scope, 2 + d);
        // Half read an argument last, whatever used it before.
        let last = match (&params[0].ty, self.rng.chance(50)) {
            (Arr, true) => format!(" + {}.size", params[0].name),
            (Ty::Box, true) => format!(" + {}.arr.size", params[0].name),
            (Duo, true) => format!(" + {}.left.size", params[0].name),
            _ => String::new(),
        };
        let body = node(Nat, &format!("(@ + @{last})"), vec![first, then]);
        let name = format!("f{}'", self.prefix);
        let fails = self.fails;
        self.define(&name, &params, &Nat, fails, body);
        Program {
            defs: self.defs,
            args: tys.iter().map(root_arg).collect(),
            prefix: self.prefix,
            fails,
            without: self.without,
        }
    }

    /// How long a ring or chain drawn as `long` is made.
    fn length(&self, long: usize) -> usize {
        if self.without.long_rings {
            long.min(SHORT)
        } else {
            long
        }
    }

    fn root_type(&mut self) -> Ty {
        match self.rng.below(7) {
            0 => Ty::Box,
            1 => Duo,
            2 => opt(Arr),
            3 => list(Arr),
            4 => pair(Arr, Nat),
            5 => Shape,
            _ => Arr,
        }
    }
}

/// An argument for `f`, `@` for each array.
fn root_arg(ty: &Ty) -> String {
    match ty {
        Ty::Box => "({ arr = @, tag = 1 }: Box)",
        Duo => "({ left = @, right = @ }: Duo)",
        Opt(_) => "(Some @)",
        List(_) => "[@, @]",
        Pair(..) => "(@, 2)",
        Shape => "(Two @ @)",
        _ => "@",
    }
    .into()
}

/// Whether `node` calls one of `names`.
fn base_calls(node: &Node, names: &[String]) -> bool {
    node.parts.iter().any(|p| match p {
        Part::Text(t) => names.iter().any(|n| t.contains(n.as_str())),
        Part::Sub(n) => base_calls(n, names),
    })
}
