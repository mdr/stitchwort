//! The random programs of [`super`]: well typed, and sure to end, by
//! construction.
//!
//! An expression is made for a type and a scope, so it checks. A function
//! recurses only on a part of its first argument, calls itself at most twice
//! in an arm, and calls earlier functions only a few times; a number that
//! counts the calls is under 5. Products are reduced. A text, list, array or
//! shape is cut to a size wherever it is given a name, handed to a function
//! or kept in the state, if what makes it can double it ([`Maker::sized`]):
//! so what a step starts from is small, however many went before.
//!
//! A guard may not perform, so an effectful function doesn't call itself in
//! one.
//!
//! A program is kept as a tree of typed pieces of text ([`Node`]), which is
//! all [`shrinks`] needs.

use std::fmt::Write as _;

use crate::effect_differential::Rng;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Ty {
    Nat,
    Int,
    Bool,
    Text,
    Nats,
    Arr,
    Opt,
    Shape,
    Rec,
    /// `Nat → Nat`.
    Fun,
    Unit,
}

use Ty::*;

/// What a variable, a parameter or a result may be.
const VALUES: [Ty; 10] = [Nat, Int, Bool, Text, Nats, Arr, Opt, Shape, Rec, Fun];

impl Ty {
    fn text(self) -> &'static str {
        match self {
            Nat => "Nat",
            Int => "Int",
            Bool => "Bool",
            Text => "Text",
            Nats => "List Nat",
            Arr => "Array Nat",
            Opt => "Option Nat",
            Shape => "Shape",
            Rec => "Rec",
            Fun => "Nat → Nat",
            Unit => "()",
        }
    }

    /// The function of [`PRELUDE`] that shows a value of this type.
    fn shower(self) -> &'static str {
        match self {
            Nat => "showNat",
            Int => "showInt",
            Bool => "showBool",
            Text => "showText",
            Nats => "showNats",
            Arr => "showArr",
            Opt => "showOpt",
            Shape => "showShape",
            Rec => "showRec",
            Fun => "showFun",
            Unit => "showUnit",
        }
    }

    fn simplest(self) -> &'static str {
        match self {
            Nat => "0",
            Int => "(0: Int)",
            Bool => "True",
            Text => "\"\"",
            Nats => "([]: List Nat)",
            Arr => "Array.replicate 0 0",
            Opt => "(None: Option Nat)",
            Shape => "Dot",
            Rec => "blank",
            Fun => "((x: Nat) => x)",
            Unit => "()",
        }
    }
}

pub const PRELUDE: &str = r#"import Std (Array, Fail, Int, List, Nat, Option, Result, State, Text, Throw)

type Shape =
  | Dot
  | Line (size: Nat) (turn: Int)
  | Label (name: Text) (inner: Shape)
  | Both (left: Shape) (right: Shape)

type Rec = { count: Nat, offset: Int, name: Text, cells: Array Nat, shape: Shape }

def blank: Rec := { count = 0, offset = 0, name = "", cells = Array.replicate 0 0, shape = Dot }

def cut: Nat → Shape → Shape
  | 0, _ => Dot
  | Succ n, Label t s => Label t (cut n s)
  | Succ n, Both a b => Both (cut n a) (cut n b)
  | _, s => s

def showNat (n: Nat): Text := "${n}"
def showInt (i: Int): Text := "${i}"
def showBool (b: Bool): Text := "${b}"
def showText (t: Text): Text := "'${t}'"
def showNats (xs: List Nat): Text := "${xs}"
def showArr (a: Array Nat): Text := "@${a.toList}"
def showOpt (o: Option Nat): Text := "${o}"
def showFun (f: Nat → Nat): Text := "fun ${f 0} ${f 3} ${f 18446744073709551615}"
def showUnit (u: ()): Text := "()"

def showShape: Shape → Text
  | Dot => "."
  | Line n i => "L${n},${i}"
  | Label t s => "[${t}:${showShape s}]"
  | Both a b => "(${showShape a} ${showShape b})"

def showRec (r: Rec): Text :=
  "<${r.count} ${r.offset} ${r.name} ${r.cells.toList} ${showShape r.shape}>"

def showPair (f: a → Text) (g: b → Text) (p: Pair a b): Text := "(${f p.fst}, ${g p.snd})"

def showResult (f: a → Text) (g: b → Text) (r: Result a b): Text := match r with
  | Ok x => "Ok ${f x}"
  | Err y => "Err ${g y}"

"#;

#[derive(Clone, Debug)]
pub struct Node {
    ty: Ty,
    parts: Vec<Part>,
}

#[derive(Clone, Debug)]
enum Part {
    Text(String),
    /// A new line, this much further in than the node.
    Line(usize),
    /// A child, whose own lines are this much further in.
    Child(usize, Node),
}

impl Node {
    fn leaf(ty: Ty, text: impl Into<String>) -> Node {
        Node {
            ty,
            parts: vec![Part::Text(text.into())],
        }
    }

    /// `template` with its `#`s replaced by `children`, in turn.
    fn of(ty: Ty, template: &str, children: Vec<Node>) -> Node {
        let mut parts = Vec::new();
        let mut children = children.into_iter();
        for (i, piece) in template.split('#').enumerate() {
            if i > 0 {
                parts.push(Part::Child(0, children.next().expect("a child for each #")));
            }
            if !piece.is_empty() {
                parts.push(Part::Text(piece.into()));
            }
        }
        assert!(children.next().is_none(), "a # for each child: {template}");
        Node { ty, parts }
    }

    fn write(&self, indent: usize, out: &mut String) {
        for part in &self.parts {
            match part {
                Part::Text(text) => out.push_str(text),
                Part::Line(more) => {
                    let _ = write!(out, "\n{:1$}", "", indent + more);
                }
                Part::Child(more, child) => child.write(indent + more, out),
            }
        }
    }

    fn size(&self) -> usize {
        1 + self.children().map(Node::size).sum::<usize>()
    }

    fn children(&self) -> impl Iterator<Item = &Node> {
        self.parts.iter().filter_map(|part| match part {
            Part::Child(_, child) => Some(child),
            _ => None,
        })
    }

    /// Whether its value can be more than a few parts larger than those of the
    /// variables in it: it puts two of them together, or repeats one, or
    /// calls a function that may.
    fn grows(&self) -> bool {
        const GROWING: [&str; 8] = [
            "++",
            ".append",
            "Both",
            ".flatMap",
            ".repeat",
            ".replace",
            "showShape",
            "(p",
        ];
        self.parts.iter().any(|part| match part {
            Part::Text(text) => GROWING.iter().any(|word| text.contains(word)),
            Part::Line(_) => false,
            Part::Child(_, child) => child.grows(),
        })
    }

    /// Every node below this one that has its type.
    fn alike<'n>(&'n self, ty: Ty, found: &mut Vec<&'n Node>) {
        for child in self.children() {
            if child.ty == ty {
                found.push(child);
            }
            child.alike(ty, found);
        }
    }

    /// This node with one part of it made smaller, the largest cuts first.
    fn shrinks(&self, out: &mut Vec<Node>) {
        let simplest = Node::leaf(self.ty, self.ty.simplest());
        if self.size() > 1 || !matches!(&self.parts[..], [Part::Text(t)] if t == self.ty.simplest())
        {
            out.push(simplest);
        }
        let mut alike = Vec::new();
        self.alike(self.ty, &mut alike);
        out.extend(alike.into_iter().cloned());
        for (i, part) in self.parts.iter().enumerate() {
            if let Part::Child(more, child) = part {
                let mut smaller = Vec::new();
                child.shrinks(&mut smaller);
                for child in smaller {
                    let mut parts = self.parts.clone();
                    parts[i] = Part::Child(*more, child);
                    out.push(Node { ty: self.ty, parts });
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
struct Definition {
    header: String,
    body: Node,
}

/// Definitions, then the lines that `main` prints.
#[derive(Clone, Debug)]
pub struct Program {
    definitions: Vec<Definition>,
    lines: Vec<Node>,
}

impl Program {
    /// The definitions' text, and the lines of `main`.
    pub fn write(&self, definitions: &mut String, main: &mut String) {
        for definition in &self.definitions {
            definitions.push_str(&definition.header);
            definition.body.write(2, definitions);
            definitions.push_str("\n\n");
        }
        for line in &self.lines {
            main.push_str("  IO.print ");
            line.write(4, main);
            main.push('\n');
        }
    }

    pub fn size(&self) -> usize {
        let bodies = self.definitions.iter().map(|d| d.body.size() + 1);
        bodies.chain(self.lines.iter().map(Node::size)).sum()
    }

    /// An argument of a call that can double what it is made from and isn't
    /// cut, which none may.
    pub fn grown_argument(&self) -> Option<String> {
        fn within(node: &Node) -> Option<String> {
            let called = matches!(&node.parts[0], Part::Text(text) if text.starts_with("(p"));
            node.children().find_map(|child| {
                let whole = matches!(&child.parts[..], [Part::Text(before), Part::Child(..), _]
                    if cut(child.ty).is_some_and(|(cut, _)| before[1..] == *cut));
                if called && cut(child.ty).is_some() && child.grows() && !whole {
                    let mut shown = String::new();
                    child.write(0, &mut shown);
                    return Some(shown);
                }
                within(child)
            })
        }
        let bodies = self.definitions.iter().map(|definition| &definition.body);
        bodies.chain(&self.lines).find_map(within)
    }

    /// Programs a step smaller, which may not check.
    pub fn shrinks(&self) -> Vec<Program> {
        let mut out = Vec::new();
        for i in 0..self.lines.len() {
            if self.lines.len() > 1 {
                let mut one = self.clone();
                one.lines = vec![self.lines[i].clone()];
                out.push(one);
            }
        }
        for i in (0..self.definitions.len()).rev() {
            let mut fewer = self.clone();
            fewer.definitions.remove(i);
            out.push(fewer);
        }
        for i in (0..self.definitions.len()).rev() {
            let mut bodies = Vec::new();
            self.definitions[i].body.shrinks(&mut bodies);
            for body in bodies {
                let mut smaller = self.clone();
                smaller.definitions[i].body = body;
                out.push(smaller);
            }
        }
        for i in 0..self.lines.len() {
            let mut lines = Vec::new();
            self.lines[i].shrinks(&mut lines);
            for line in lines {
                let mut smaller = self.clone();
                smaller.lines[i] = line;
                out.push(smaller);
            }
        }
        out.retain(|p| p.size() <= self.size());
        out
    }
}

/// A module of `programs`.
pub fn module(programs: &[&Program]) -> String {
    let mut source = PRELUDE.to_string();
    let mut main = String::from("def main(): {IO} () :=\n");
    for program in programs {
        program.write(&mut source, &mut main);
    }
    source + &main
}

#[derive(Clone, Debug)]
struct Function {
    name: String,
    params: Vec<Ty>,
    /// Whether the first parameter counts the calls left, so must be small.
    counts: bool,
    /// Whether it performs, so can't be called in a guard.
    performs: bool,
    result: Ty,
}

/// The abilities of an effectful function: `State` of a type, `Fail`, and
/// `Throw` of a type.
#[derive(Clone, Copy, Debug)]
struct Row {
    state: Ty,
    error: Ty,
}

impl Row {
    fn text(self) -> String {
        format!(
            "{{State ({}), Fail, Throw ({})}}",
            self.state.text(),
            self.error.text()
        )
    }
}

#[derive(Clone, Default)]
struct Scope {
    vars: Vec<(String, Ty)>,
    /// Those that stand for another expression: bound by a `let`, or matched
    /// already. A `match` on several values refuses one that is part of
    /// another (`E-MATCH-MOTIVE`), so these are matched alone.
    known: Vec<String>,
    /// The function being defined and the parts of its first argument that
    /// it may call itself on.
    own: Option<(Function, Vec<String>)>,
}

struct Maker {
    rng: Rng,
    program: usize,
    named: usize,
    functions: Vec<Function>,
    /// Calls that the definition being made may still have.
    calls: usize,
    own_calls: usize,
}

const NUMBERS: [&str; 22] = [
    "0",
    "1",
    "2",
    "3",
    "4",
    "7",
    "10",
    "255",
    "2147483647",
    "2147483648",
    "4294967295",
    "4294967296",
    "9007199254740991",
    "9007199254740993",
    "4611686018427387904",
    "9223372036854775807",
    "9223372036854775808",
    "18446744073709551615",
    "18446744073709551616",
    "18446744073709551629",
    "340282366920938463463374607431768211455",
    "340282366920938463463374607431768211456",
];
const TEXTS: [&str; 9] = ["", "a", "ab", "abc", "é", "-12", "37", " x y ", "aé"];
/// What products are reduced by.
const LIMITS: [&str; 4] = [
    "1000003",
    "4294967296",
    "18446744073709551616",
    "340282366920938463463374607431768211507",
];

/// What is written before and after a `ty` to cut it to a size, for a type
/// whose values have one. A record's parts are cut as it is made.
fn cut(ty: Ty) -> Option<(&'static str, &'static str)> {
    match ty {
        Text => Some(("(", ").take 30")),
        Nats | Arr => Some(("(", ").take 8")),
        Shape => Some(("cut 4 (", ")")),
        _ => None,
    }
}

/// `node`, cut to a size if its value can grow. Any other is left as it is:
/// a variable handed on whole is how an array is given up or shared.
fn cut_to_size(node: Node) -> Node {
    match cut(node.ty) {
        Some((before, after)) if node.grows() => {
            Node::of(node.ty, &format!("({before}#{after})"), vec![node])
        }
        _ => node,
    }
}

/// `text` with the variable `from` called `to`.
fn renamed(text: &str, from: &str, to: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(from) {
        let after = &rest[at + from.len()..];
        let whole = !after.starts_with(|c: char| c.is_ascii_digit());
        out.push_str(&rest[..at]);
        out.push_str(if whole { to } else { from });
        rest = after;
    }
    out + rest
}

impl Maker {
    fn below(&mut self, n: usize) -> usize {
        self.rng.below(n as u64) as usize
    }

    fn percent(&mut self, n: u64) -> bool {
        self.rng.chance(n, 100)
    }

    fn fresh(&mut self) -> String {
        self.named += 1;
        format!("v{}", self.named)
    }

    fn number(&mut self) -> &'static str {
        if self.percent(60) {
            self.rng.pick(&NUMBERS[..7])
        } else {
            self.rng.pick(&NUMBERS)
        }
    }

    fn integer(&mut self) -> String {
        let n = self.number();
        if self.percent(50) && n != "0" {
            format!("-{n}")
        } else {
            n.into()
        }
    }

    fn literal(&mut self, ty: Ty) -> Node {
        let text = match ty {
            Nat => self.number().to_string(),
            Int => format!("({}: Int)", self.integer()),
            Bool => self.rng.pick(&["True", "False"]).into(),
            Text => format!("\"{}\"", self.rng.pick(&TEXTS)),
            Nats | Arr => {
                let count = self.below(4);
                let items: Vec<&str> = (0..count).map(|_| self.number()).collect();
                let list = format!("([{}]: List Nat)", items.join(", "));
                if ty == Nats {
                    list
                } else {
                    format!("{list}.toArray")
                }
            }
            Opt if self.percent(70) => format!("(Some {})", self.number()),
            Shape => match self.below(4) {
                0 => "Dot".into(),
                1 | 2 => format!("(Line {} ({}))", self.number(), self.integer()),
                _ => format!("(Label \"{}\" (Line 3 (-1)))", self.rng.pick(&TEXTS)),
            },
            Rec => format!(
                "({{ count = {}, offset = {}, name = \"{}\", cells = [1, 2].toArray, shape = \
                 Dot }}: Rec)",
                self.number(),
                self.integer(),
                self.rng.pick(&TEXTS)
            ),
            Fun => format!("((x: Nat) => x + {})", self.number()),
            Opt | Unit => ty.simplest().into(),
        };
        Node::leaf(ty, text)
    }

    fn variable(&mut self, scope: &Scope, ty: Ty) -> Option<String> {
        let fitting: Vec<&String> = (scope.vars.iter())
            .filter(|(_, t)| *t == ty)
            .map(|(name, _)| name)
            .collect();
        (!fitting.is_empty()).then(|| fitting[self.below(fitting.len())].clone())
    }

    fn atom(&mut self, scope: &Scope, ty: Ty) -> Node {
        match self.variable(scope, ty) {
            Some(name) if self.percent(75) => Node::leaf(ty, name),
            _ => self.literal(ty),
        }
    }

    /// A call of `function`, whose first argument is `first` if given.
    fn call(
        &mut self,
        scope: &Scope,
        function: &Function,
        first: Option<String>,
        depth: usize,
    ) -> Node {
        let mut template = format!("({}", function.name);
        let mut arguments = Vec::new();
        for (i, &ty) in function.params.iter().enumerate() {
            if let (0, Some(first)) = (i, &first) {
                let _ = write!(template, " {first}");
                continue;
            }
            let argument = self.sized(scope, ty, depth);
            template.push_str(if i == 0 && function.counts {
                " (# % 5)"
            } else {
                " (#)"
            });
            arguments.push(argument);
        }
        template.push(')');
        Node::of(function.result, &template, arguments)
    }

    /// A lambda from a `Nat` whose body has type `ty`.
    fn lambda(&mut self, scope: &Scope, ty: Ty, depth: usize) -> Node {
        let name = self.fresh();
        let mut inside = scope.clone();
        inside.vars.push((name.clone(), Nat));
        let body = self.expr(&inside, ty, depth);
        // Not a `Fun` unless its result is a `Nat`.
        let whole = if ty == Nat { Fun } else { Unit };
        Node::of(whole, &format!("({name} => #)"), vec![body])
    }

    /// [`Maker::expr`], cut to a size if its value can grow: for one that is
    /// used again, by name or by the next call.
    fn sized(&mut self, scope: &Scope, ty: Ty, depth: usize) -> Node {
        let node = self.expr(scope, ty, depth);
        cut_to_size(node)
    }

    fn expr(&mut self, scope: &Scope, ty: Ty, depth: usize) -> Node {
        if depth == 0 || self.percent(12) {
            return self.atom(scope, ty);
        }
        let d = depth - 1;
        if self.percent(25) {
            if let Some((own, parts)) = &scope.own
                && own.result == ty
                && self.own_calls > 0
            {
                self.own_calls -= 1;
                let part = parts[self.below(parts.len())].clone();
                return self.call(scope, &own.clone(), Some(part), d);
            }
            let fitting: Vec<Function> = (self.functions.iter())
                .filter(|f| f.result == ty)
                .cloned()
                .collect();
            if !fitting.is_empty() && self.calls > 0 {
                self.calls -= 1;
                let function = fitting[self.below(fitting.len())].clone();
                return self.call(scope, &function, None, d);
            }
        }
        if self.percent(10) {
            let parts = vec![
                self.expr(scope, Bool, d),
                self.expr(scope, ty, d),
                self.expr(scope, ty, d),
            ];
            return Node::of(ty, "(if # then # else #)", parts);
        }
        if self.percent(8) {
            let name = self.fresh();
            let of = self.rng.pick(&VALUES);
            let value = self.sized(scope, of, d);
            let mut inside = scope.clone();
            inside.vars.push((name.clone(), of));
            let body = self.expr(&inside, ty, d);
            let template = format!("(let {name}: {} := #; #)", of.text());
            return Node::of(ty, &template, vec![value, body]);
        }
        self.operation(scope, ty, d)
    }

    /// An operation whose result is a `ty`, on expressions of depth `d`.
    fn operation(&mut self, scope: &Scope, ty: Ty, d: usize) -> Node {
        let limit = self.rng.pick(&LIMITS);
        // `~` in a template is a function from `Nat`, whose result is the
        // type after it.
        let reduced = format!("((# * #) % {limit})");
        let (template, types): (&str, &[Ty]) = match ty {
            Nat => self.rng.pick(&[
                ("(# + #)", &[Nat, Nat] as &[Ty]),
                ("(# + #)", &[Nat, Nat]),
                ("(# - #)", &[Nat, Nat]),
                ("(# - #)", &[Nat, Nat]),
                ("*", &[Nat, Nat]),
                ("*", &[Nat, Nat]),
                ("(# / #)", &[Nat, Nat]),
                ("(# % #)", &[Nat, Nat]),
                ("(Succ #)", &[Nat]),
                ("(Nat.min # #)", &[Nat, Nat]),
                ("(Nat.max # #)", &[Nat, Nat]),
                ("(Nat.gcd # #)", &[Nat, Nat]),
                ("(Nat.and # #)", &[Nat, Nat]),
                ("(Nat.or # #)", &[Nat, Nat]),
                ("(Nat.xor # #)", &[Nat, Nat]),
                ("(Nat.shiftLeft # (# % 70))", &[Nat, Nat]),
                ("(Nat.shiftRight # (# % 70))", &[Nat, Nat]),
                ("(Nat.log2 #)", &[Nat]),
                ("(Nat.pow (# % 9) (# % 40))", &[Nat, Nat]),
                ("(#).toNat", &[Int]),
                ("(Int.natAbs #)", &[Int]),
                ("(#).length", &[Text]),
                ("(#).length", &[Nats]),
                ("(#).sum", &[Nats]),
                ("((#).getOr # #)", &[Nats, Nat, Nat]),
                ("((#).foldLeft # (acc => ~))", &[Nats, Nat, Nat]),
                ("((#).foldRight # (item => ~))", &[Nats, Nat, Nat]),
                ("(#).size", &[Arr]),
                ("((#).getOr # #)", &[Arr, Nat, Nat]),
                ("((#).getOr # #)", &[Arr, Nat, Nat]),
                ("((#).getOr #)", &[Opt, Nat]),
                ("(#).count", &[Rec]),
                ("(# #)", &[Fun, Nat]),
                ("(# #)", &[Fun, Nat]),
            ]),
            Int => self.rng.pick(&[
                ("(# + #)", &[Int, Int] as &[Ty]),
                ("(# - #)", &[Int, Int]),
                ("(# - #)", &[Int, Int]),
                ("*", &[Int, Int]),
                ("*", &[Int, Int]),
                ("(# / #)", &[Int, Int]),
                ("(# % #)", &[Int, Int]),
                ("(Int.tdiv # #)", &[Int, Int]),
                ("(Int.tmod # #)", &[Int, Int]),
                ("(Int.fdiv # #)", &[Int, Int]),
                ("(Int.fmod # #)", &[Int, Int]),
                ("(Nat.toInt #)", &[Nat]),
                ("(Nat.toInt #)", &[Nat]),
                ("(NegSucc #)", &[Nat]),
                ("(Int.neg #)", &[Int]),
                ("(Int.abs #)", &[Int]),
                ("(Int.sign #)", &[Int]),
                ("(#).offset", &[Rec]),
                ("((#).toInt.getOr #)", &[Text, Int]),
            ]),
            Bool => self.rng.pick(&[
                ("(# == #)", &[Nat, Nat] as &[Ty]),
                ("(# < #)", &[Nat, Nat]),
                ("(# <= #)", &[Nat, Nat]),
                ("(# != #)", &[Nat, Nat]),
                ("(# == #)", &[Int, Int]),
                ("(# < #)", &[Int, Int]),
                ("(# <= #)", &[Int, Int]),
                ("(# == #)", &[Text, Text]),
                ("(Text.less # #)", &[Text, Text]),
                ("(# == #)", &[Nats, Nats]),
                ("(# == #)", &[Opt, Opt]),
                ("(# && #)", &[Bool, Bool]),
                ("(# || #)", &[Bool, Bool]),
                ("(not #)", &[Bool]),
                ("((#).startsWith #)", &[Text, Text]),
                ("((#).contains #)", &[Text, Text]),
                ("(#).isEmpty", &[Arr]),
                ("(#).isSome", &[Opt]),
                ("((#).any ~)", &[Nats, Bool]),
                ("((#).all ~)", &[Nats, Bool]),
            ]),
            Text => self.rng.pick(&[
                ("(# ++ #)", &[Text, Text] as &[Ty]),
                ("(# ++ #)", &[Text, Text]),
                ("\"${#}|${#}\"", &[Nat, Text]),
                ("\"${#},${showBool #}\"", &[Int, Bool]),
                ("((#).take #)", &[Text, Nat]),
                ("((#).drop #)", &[Text, Nat]),
                ("(#).reverse", &[Text]),
                ("(#).trim", &[Text]),
                ("((#).repeat (# % 4))", &[Text, Nat]),
                ("((#).replace # #)", &[Text, Text, Text]),
                ("(#).toAsciiUpper", &[Text]),
                ("((#).padLeft (# % 6) '*')", &[Text, Nat]),
                ("(#).name", &[Rec]),
                ("(showShape #)", &[Shape]),
            ]),
            Nats => self.rng.pick(&[
                ("[#, ..#]", &[Nat, Nats] as &[Ty]),
                ("[#, #]", &[Nat, Nat]),
                ("(# ++ #)", &[Nats, Nats]),
                ("((#).map ~)", &[Nats, Nat]),
                ("((#).filter ~)", &[Nats, Bool]),
                ("((#).take #)", &[Nats, Nat]),
                ("((#).drop #)", &[Nats, Nat]),
                ("(#).reverse", &[Nats]),
                ("(#).sort", &[Nats]),
                ("((#).flatMap ~)", &[Nats, Nats]),
                ("(#).toList", &[Arr]),
                ("(List.range 0 (# % 6))", &[Nat]),
            ]),
            Arr => self.rng.pick(&[
                ("(#).toArray", &[Nats] as &[Ty]),
                ("(Array.replicate (# % 6) #)", &[Nat, Nat]),
                ("((#).set # #)", &[Arr, Nat, Nat]),
                ("((#).set # #)", &[Arr, Nat, Nat]),
                ("((#).push #)", &[Arr, Nat]),
                ("((#).swap # #)", &[Arr, Nat, Nat]),
                ("((#).modify # ~)", &[Arr, Nat, Nat]),
                ("((#).map ~)", &[Arr, Nat]),
                ("((#).append #)", &[Arr, Arr]),
                ("(#).reverse", &[Arr]),
                ("(#).cells", &[Rec]),
            ]),
            Opt => self.rng.pick(&[
                ("(Some #)", &[Nat] as &[Ty]),
                ("((#).get #)", &[Arr, Nat]),
                ("(#).last", &[Nats]),
                ("(#).toNat", &[Text]),
                ("((#).find ~)", &[Nats, Bool]),
                ("((#).map ~)", &[Opt, Nat]),
                ("((#).filter ~)", &[Opt, Bool]),
                ("((#).orElse #)", &[Opt, Opt]),
            ]),
            Shape => self.rng.pick(&[
                ("(Line # #)", &[Nat, Int] as &[Ty]),
                ("(Label # #)", &[Text, Shape]),
                ("(Both # #)", &[Shape, Shape]),
                ("(Both # #)", &[Shape, Shape]),
                ("(cut (# % 4) #)", &[Nat, Shape]),
                ("(#).shape", &[Rec]),
            ]),
            Rec => match self.variable(scope, Rec) {
                Some(name) if self.percent(70) => {
                    let (field, of) = self.rng.pick(&[
                        ("count", Nat),
                        ("offset", Int),
                        ("name", Text),
                        ("cells", Arr),
                        ("shape", Shape),
                    ]);
                    let value = self.sized(scope, of, d);
                    return Node::of(Rec, &format!("{{ {name} | {field} = # }}"), vec![value]);
                }
                _ => (
                    "({ count = #, offset = #, name = #, cells = #, shape = # }: Rec)",
                    &[Nat, Int, Text, Arr, Shape],
                ),
            },
            Fun => {
                let partial: Vec<Function> = (self.functions.iter())
                    .filter(|f| f.result == Nat && f.params.len() > 1)
                    .filter(|f| f.params.last() == Some(&Nat))
                    .cloned()
                    .collect();
                if !partial.is_empty() && self.calls > 0 && self.percent(40) {
                    self.calls -= 1;
                    let mut function = partial[self.below(partial.len())].clone();
                    function.params.pop();
                    function.result = Fun;
                    return self.call(scope, &function, None, d);
                }
                // Its parameter's type is written: where the place says none,
                // as in `State.eval (x => 3)`, it is asked for.
                let name = self.fresh();
                let mut inside = scope.clone();
                inside.vars.push((name.clone(), Nat));
                let body = self.expr(&inside, Nat, d);
                return Node::of(Fun, &format!("(({name}: Nat) => #)"), vec![body]);
            }
            Unit => ("()", &[]),
        };
        let template = if template == "*" { &reduced } else { template };
        let holes: Vec<char> = template
            .chars()
            .filter(|c| matches!(c, '#' | '~'))
            .collect();
        // These multiply the sizes of their parts, and a record keeps its.
        let multiplies =
            ty == Rec || template.contains(".flatMap") || template.contains(".replace");
        let children = (holes.iter().zip(types))
            .map(|(hole, &of)| match hole {
                '~' => self.lambda(scope, of, d),
                _ if multiplies => self.sized(scope, of, d),
                _ => self.expr(scope, of, d),
            })
            .collect();
        Node::of(ty, &template.replace('~', "#"), children)
    }

    /// A pattern for a `ty`, and what it binds.
    fn pattern(&mut self, ty: Ty, depth: usize, binds: &mut Vec<(String, Ty)>) -> String {
        let choice = self.below(100);
        if matches!(ty, Arr | Fun | Unit) || depth == 0 && choice < 60 || choice < 25 {
            if self.percent(35) {
                return "_".into();
            }
            let name = self.fresh();
            binds.push((name.clone(), ty));
            return name;
        }
        if choice < 45 {
            let mut first = Vec::new();
            let one = self.part(ty, depth, &mut first);
            for _ in 0..6 {
                let mut second = Vec::new();
                let mut other = self.part(ty, depth, &mut second);
                let mut theirs = second.clone();
                let fits = first.len() == second.len()
                    && first.iter().all(|(name, of)| {
                        match theirs.iter().position(|(_, their)| their == of) {
                            Some(at) => {
                                let (old, _) = theirs.remove(at);
                                other = renamed(&other, &old, name);
                                true
                            }
                            None => false,
                        }
                    });
                if fits && other != one {
                    binds.extend(first);
                    return format!("({one} | {other})");
                }
            }
            binds.extend(first);
            return one;
        }
        self.part(ty, depth, binds)
    }

    /// A pattern that looks at the value.
    fn part(&mut self, ty: Ty, depth: usize, binds: &mut Vec<(String, Ty)>) -> String {
        let d = depth.saturating_sub(1);
        match ty {
            Nat => match self.below(4) {
                0 => format!("(Succ {})", self.pattern(Nat, d, binds)),
                1 => format!("(Succ (Succ {}))", self.pattern(Nat, d, binds)),
                _ => self.number().into(),
            },
            Int => match self.below(5) {
                0 => format!("(OfNat {})", self.pattern(Nat, d, binds)),
                1 => format!("(NegSucc {})", self.pattern(Nat, d, binds)),
                _ => format!("({})", self.integer()),
            },
            Bool => self.rng.pick(&["True", "False"]).into(),
            Text => {
                let text = self.rng.pick(&TEXTS);
                if self.percent(35) && !text.is_empty() {
                    let rest = self.fresh();
                    binds.push((rest.clone(), Text));
                    format!("(\"{text}\" ++ {rest})")
                } else {
                    format!("\"{text}\"")
                }
            }
            Nats => {
                let count = self.below(4);
                let mut items: Vec<String> =
                    (0..count).map(|_| self.pattern(Nat, d, binds)).collect();
                if count > 0 && self.percent(60) {
                    let rest = self.fresh();
                    binds.push((rest.clone(), Nats));
                    items.push(format!("..{rest}"));
                }
                format!("[{}]", items.join(", "))
            }
            Opt if self.percent(30) => "None".into(),
            Opt => format!("(Some {})", self.pattern(Nat, d, binds)),
            Shape => match self.below(4) {
                0 => "Dot".into(),
                1 => {
                    let size = self.pattern(Nat, d, binds);
                    format!("(Line {size} {})", self.pattern(Int, d, binds))
                }
                2 => {
                    let name = self.pattern(Text, d, binds);
                    format!("(Label {name} {})", self.pattern(Shape, d, binds))
                }
                _ => {
                    let left = self.pattern(Shape, d, binds);
                    format!("(Both {left} {})", self.pattern(Shape, d, binds))
                }
            },
            Rec => {
                let count = self.pattern(Nat, d, binds);
                match self.below(3) {
                    0 => format!("{{ count = {count}, .. }}"),
                    1 => {
                        let shape = self.pattern(Shape, d, binds);
                        format!("{{ count = {count}, shape = {shape}, .. }}")
                    }
                    _ => {
                        let name = self.pattern(Text, d, binds);
                        let offset = self.pattern(Int, d, binds);
                        format!("{{ name = {name}, offset = {offset}, count = {count}, .. }}")
                    }
                }
            }
            Arr | Fun | Unit => "_".into(),
        }
    }

    /// A `match` whose arms' bodies are made by `body`.
    fn matching(
        &mut self,
        scope: &Scope,
        ty: Ty,
        mut body: impl FnMut(&mut Maker, &Scope) -> Node,
    ) -> Node {
        let count = 1 + self.below(3);
        let mut parts = Vec::new();
        let mut types = Vec::new();
        let mut matched: Vec<String> = Vec::new();
        let mut free: Vec<(String, Ty)> = (scope.vars.iter())
            .filter(|(name, of)| !scope.known.contains(name) && !matches!(of, Arr | Fun | Unit))
            .cloned()
            .collect();
        if count > 1 && free.len() >= count {
            for _ in 0..count {
                let (name, of) = free.swap_remove(self.below(free.len()));
                matched.push(name);
                types.push(of);
            }
            parts.push(Part::Text(format!("match {}", matched.join(", "))));
        } else {
            let of = self
                .rng
                .pick(&[Nat, Int, Bool, Text, Nats, Opt, Shape, Rec]);
            types.push(of);
            parts.push(Part::Text("match ".into()));
            parts.push(Part::Child(0, self.sized(scope, of, 2)));
        }
        parts.push(Part::Text(" with".into()));
        let arms = 1 + self.below(4);
        for i in 0..=arms {
            let mut inside = scope.clone();
            let mut patterns = Vec::new();
            for &of in &types {
                let mut binds = Vec::new();
                patterns.push(if i == arms {
                    self.rest(of, &mut binds)
                } else {
                    self.pattern(of, 2, &mut binds)
                });
                inside.vars.extend(binds);
            }
            inside.known.extend(matched.iter().cloned());
            parts.push(Part::Line(2));
            parts.push(Part::Text(format!("| {}", patterns.join(", "))));
            if i < arms && self.percent(20) {
                let mut guard = inside.clone();
                guard.own = guard.own.filter(|(own, _)| !own.performs);
                parts.push(Part::Text(" if ".into()));
                parts.push(Part::Child(0, self.expr(&guard, Bool, 2)));
            }
            parts.push(Part::Text(" =>".into()));
            parts.push(Part::Line(4));
            parts.push(Part::Child(4, body(self, &inside)));
        }
        Node { ty, parts }
    }

    /// The last arm's pattern: it matches everything.
    fn rest(&mut self, ty: Ty, binds: &mut Vec<(String, Ty)>) -> String {
        if self.percent(50) {
            return "_".into();
        }
        let name = self.fresh();
        binds.push((name.clone(), ty));
        name
    }

    /// Lines that end in a `ty`: some `let`s, then an expression or a match.
    fn block(&mut self, scope: &Scope, ty: Ty, depth: usize) -> Node {
        let mut inside = scope.clone();
        let mut parts = Vec::new();
        for _ in 0..self.below(3) {
            let name = self.fresh();
            let of = self.rng.pick(&VALUES);
            let value = self.sized(&inside, of, 2);
            parts.push(Part::Text(format!("let {name}: {} := ", of.text())));
            parts.push(Part::Child(4, value));
            parts.push(Part::Line(0));
            inside.known.push(name.clone());
            inside.vars.push((name, of));
        }
        let last = if depth > 0 && self.percent(55) {
            self.matching(&inside, ty, |maker, scope| {
                maker.block(scope, ty, depth - 1)
            })
        } else {
            self.expr(&inside, ty, 3)
        };
        parts.push(Part::Child(0, last));
        Node { ty, parts }
    }

    /// Cuts `body`, the result of a function that calls itself, to a size.
    fn limited(&mut self, body: Node) -> Node {
        let ty = body.ty;
        let Some((before, after)) = cut(ty) else {
            return body;
        };
        Node {
            ty,
            parts: vec![
                Part::Text(before.into()),
                Part::Line(2),
                Part::Child(2, body),
                Part::Text(after.into()),
            ],
        }
    }

    /// A function that calls itself on parts of its first argument, or one
    /// that doesn't call itself.
    fn function(&mut self) -> Definition {
        self.calls = 2;
        let name = format!("p{}f{}", self.program, self.functions.len());
        let on = if self.percent(60) {
            Some(self.rng.pick(&[Nat, Nats, Shape]))
        } else {
            None
        };
        let mut params: Vec<Ty> = on.into_iter().collect();
        for _ in 0..1 + self.below(3) {
            params.push(self.rng.pick(&VALUES));
        }
        let function = Function {
            name: name.clone(),
            params: params.clone(),
            counts: on == Some(Nat),
            performs: false,
            result: self.rng.pick(&VALUES),
        };
        let mut scope = Scope::default();
        let mut header = format!("def {name}");
        for ty in params {
            let name = self.fresh();
            let _ = write!(header, " ({name}: {})", ty.text());
            scope.vars.push((name, ty));
        }
        let ty = function.result;
        let _ = write!(header, ": {} :=\n  ", ty.text());
        let body = match on {
            None => {
                self.own_calls = 0;
                self.block(&scope, ty, 2)
            }
            Some(on) => {
                let node = self.recursive(&scope, on, &function, |maker, scope| {
                    let body = maker.block(scope, ty, 1);
                    maker.limited(body)
                });
                Node { ty, ..node }
            }
        };
        self.functions.push(function);
        Definition { header, body }
    }

    /// A match on the first parameter of `function`, each arm of which may
    /// call it on parts of the argument.
    fn recursive(
        &mut self,
        scope: &Scope,
        on: Ty,
        function: &Function,
        mut body: impl FnMut(&mut Maker, &Scope) -> Node,
    ) -> Node {
        let mut parts = vec![Part::Text(format!("match {} with", scope.vars[0].0))];
        let names: Vec<String> = (0..4).map(|_| self.fresh()).collect();
        let [a, b, c, d] = &names[..] else {
            unreachable!("four names")
        };
        // A pattern, what it binds, and which of those the function may be
        // called on.
        type Arm = (String, Vec<(String, Ty)>, Vec<String>);
        let mut arms: Vec<Arm> = Vec::new();
        match on {
            Nat => {
                arms.push(("0".into(), vec![], vec![]));
                if self.percent(30) {
                    arms.push(("3".into(), vec![], vec![]));
                }
                if self.percent(30) {
                    let binds = vec![(a.clone(), Nat)];
                    arms.push((format!("Succ (Succ {a})"), binds, vec![a.clone()]));
                }
                let binds = vec![(b.clone(), Nat)];
                arms.push((format!("Succ {b}"), binds, vec![b.clone()]));
            }
            Nats => {
                if self.percent(40) {
                    let binds = vec![(a.clone(), Nat), (b.clone(), Nat), (c.clone(), Nats)];
                    arms.push((format!("[{a}, {b}, ..{c}]"), binds, vec![c.clone()]));
                }
                let binds = vec![(d.clone(), Nat), (c.clone(), Nats)];
                arms.push((format!("[{d}, ..{c}]"), binds, vec![c.clone()]));
                arms.push(("[]".into(), vec![], vec![]));
            }
            _ => {
                arms.push(("Dot".into(), vec![], vec![]));
                let binds = vec![(a.clone(), Nat), (b.clone(), Int)];
                arms.push((format!("Line {a} {b}"), binds, vec![]));
                let binds = vec![(c.clone(), Text), (a.clone(), Shape)];
                arms.push((format!("Label {c} {a}"), binds, vec![a.clone()]));
                let binds = vec![(b.clone(), Shape), (d.clone(), Shape)];
                arms.push((format!("Both {b} {d}"), binds, vec![b.clone(), d.clone()]));
            }
        }
        for (pattern, binds, smaller) in arms {
            // A list or a label has one part that is nearly all of it, so
            // two calls on it would double the work at each step.
            self.own_calls = if on == Nat || smaller.len() == 2 {
                2
            } else {
                1
            };
            let mut inside = scope.clone();
            inside.vars.extend(binds);
            inside.known.push(scope.vars[0].0.clone());
            inside.own = (!smaller.is_empty()).then(|| (function.clone(), smaller));
            parts.push(Part::Line(2));
            parts.push(Part::Text(format!("| {pattern} =>")));
            parts.push(Part::Line(4));
            parts.push(Part::Child(4, body(self, &inside)));
        }
        Node { ty: Unit, parts }
    }

    /// Statements in `row`, then a `ty`.
    fn effects(&mut self, scope: &Scope, row: Row, ty: Ty, depth: usize) -> Node {
        let mut inside = scope.clone();
        let mut parts = Vec::new();
        for _ in 0..1 + self.below(4) {
            let (template, children, binds): (String, Vec<Part>, Option<Ty>) = match self.below(12)
            {
                0 | 1 => ("State.get ()".into(), vec![], Some(row.state)),
                2 => {
                    let value = self.sized(&inside, row.state, 2);
                    ("State.put (#)".into(), vec![Part::Child(4, value)], None)
                }
                3 | 4 => {
                    let old = self.fresh();
                    let mut within = inside.clone();
                    within.vars.push((old.clone(), row.state));
                    within.own = None;
                    let value = self.sized(&within, row.state, 2);
                    (
                        format!("State.modify ({old} => #)"),
                        vec![Part::Child(4, value)],
                        None,
                    )
                }
                5 => {
                    let children = vec![
                        Part::Child(4, self.expr(&inside, Bool, 2)),
                        Part::Child(4, self.expr(&inside, Text, 1)),
                    ];
                    ("if # then Fail.fail # else ()".into(), children, None)
                }
                6 => {
                    let children = vec![
                        Part::Child(4, self.expr(&inside, Bool, 2)),
                        Part::Child(4, self.sized(&inside, row.error, 1)),
                    ];
                    ("if # then Throw.throw # else ()".into(), children, None)
                }
                7 if depth > 0 => {
                    let of = self.rng.pick(&VALUES);
                    let children = vec![
                        Part::Child(4, self.sized(&inside, of, 1)),
                        Part::Child(4, self.effects(&inside, row, of, depth - 1)),
                    ];
                    ("Fail.orElse (#) (() =>\n#)".into(), children, Some(of))
                }
                8 if depth > 0 => {
                    let of = self.rng.pick(&VALUES);
                    let error = self.fresh();
                    let mut within = inside.clone();
                    within.vars.push((error.clone(), row.error));
                    let children = vec![
                        Part::Child(4, self.sized(&within, of, 1)),
                        Part::Child(4, self.effects(&inside, row, of, depth - 1)),
                    ];
                    let template = format!(
                        "Throw.recover (({error}: {}) => #) (() =>\n#)",
                        row.error.text()
                    );
                    (template, children, Some(of))
                }
                9 if depth > 0 => {
                    let of = self.rng.pick(&VALUES);
                    let handler = self.rng.pick(&["State.eval", "State.exec"]);
                    let result = if handler == "State.eval" {
                        of
                    } else {
                        row.state
                    };
                    let children = vec![
                        Part::Child(4, self.sized(&inside, row.state, 1)),
                        Part::Child(4, self.effects(&inside, row, of, depth - 1)),
                    ];
                    let template = format!("{handler} (#) (() =>\n#)");
                    (template, children, Some(result))
                }
                10 if depth > 0 => {
                    let item = self.fresh();
                    let mut within = inside.clone();
                    within.vars.push((item.clone(), Nat));
                    within.own = None;
                    let children = vec![
                        Part::Child(4, self.sized(&inside, Nats, 1)),
                        Part::Child(4, self.effects(&within, row, Nat, depth - 1)),
                    ];
                    (format!("(#).map ({item} =>\n#)"), children, Some(Nats))
                }
                _ => {
                    let own = inside.own.clone().filter(|_| self.own_calls > 0);
                    if let Some((own, smaller)) = own {
                        self.own_calls -= 1;
                        let part = smaller[self.below(smaller.len())].clone();
                        let call = self.call(&inside, &own, Some(part), 1);
                        ("#".into(), vec![Part::Child(4, call)], Some(own.result))
                    } else {
                        let of = self.rng.pick(&VALUES);
                        let value = self.sized(&inside, of, 2);
                        ("#".into(), vec![Part::Child(4, value)], Some(of))
                    }
                }
            };
            let mut statement = Vec::new();
            if let Some(of) = binds {
                let name = self.fresh();
                statement.push(Part::Text(format!("let {name}: {} := ", of.text())));
                inside.known.push(name.clone());
                inside.vars.push((name, of));
            }
            let mut children = children.into_iter();
            for (i, piece) in template.split('#').enumerate() {
                if i > 0 {
                    statement.push(children.next().expect("a child for each #"));
                }
                match piece.strip_suffix('\n') {
                    Some(piece) => {
                        statement.push(Part::Text(piece.into()));
                        statement.push(Part::Line(4));
                    }
                    None => statement.push(Part::Text(piece.into())),
                }
            }
            parts.extend(statement);
            parts.push(Part::Line(0));
        }
        inside.own = None;
        let last = if depth > 0 && self.percent(35) {
            let mut within = inside.clone();
            within.own = scope.own.clone();
            self.matching(&within, ty, |maker, scope| {
                maker.effects(scope, row, ty, depth - 1)
            })
        } else {
            self.sized(&inside, ty, 2)
        };
        parts.push(Part::Child(0, last));
        Node { ty, parts }
    }

    /// A function in [`Row`], and a line for each order of its handlers.
    fn effectful(&mut self) -> (Definition, Vec<Node>) {
        self.calls = 2;
        let name = format!("p{}e", self.program);
        let row = Row {
            state: self.rng.pick(&[Nat, Int, Text, Nats, Arr, Shape, Rec, Fun]),
            error: self.rng.pick(&[Nat, Int, Text, Shape, Opt]),
        };
        let extra = self.rng.pick(&VALUES);
        let ty = self.rng.pick(&VALUES);
        let function = Function {
            name: name.clone(),
            params: vec![Nat, extra],
            counts: true,
            performs: true,
            result: ty,
        };
        let mut scope = Scope::default();
        let (count, other) = (self.fresh(), self.fresh());
        let header = format!(
            "def {name} ({count}: Nat) ({other}: {}): {} {} :=\n  ",
            extra.text(),
            row.text(),
            ty.text()
        );
        scope.vars.push((count, Nat));
        scope.vars.push((other, extra));
        let node = self.recursive(&scope, Nat, &function, |maker, scope| {
            maker.effects(scope, row, ty, 1)
        });
        let body = Node { ty, ..node };
        let mut lines = Vec::new();
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let nothing = Scope::default();
            let argument = self.expr(&nothing, extra, 1);
            let count = self.below(4);
            let mut template = format!("{name} {count} (#)");
            let mut children = vec![argument];
            let mut shower = ty.shower().to_string();
            for handler in order {
                (template, shower) = match handler {
                    0 => {
                        children.insert(0, self.literal(row.state));
                        (
                            format!("State.run (#) (() => {template})"),
                            format!("(showPair {} {shower})", row.state.shower()),
                        )
                    }
                    1 => (
                        format!("Fail.toResult (() => {template})"),
                        format!("(showResult {shower} showText)"),
                    ),
                    _ => (
                        format!(
                            "Throw.toResult [err := {}] (() => {template})",
                            row.error.text()
                        ),
                        format!("(showResult {shower} {})", row.error.shower()),
                    ),
                };
            }
            lines.push(Node::of(
                Text,
                &format!("({shower} ({template}))"),
                children,
            ));
        }
        (Definition { header, body }, lines)
    }
}

/// Program `number` of its module, from `rng`.
pub fn program(rng: Rng, number: usize) -> Program {
    let mut maker = Maker {
        rng,
        program: number,
        named: 0,
        functions: Vec::new(),
        calls: 0,
        own_calls: 0,
    };
    let mut program = Program {
        definitions: Vec::new(),
        lines: Vec::new(),
    };
    for _ in 0..1 + maker.below(4) {
        let definition = maker.function();
        program.definitions.push(definition);
        let function = maker.functions.last().expect("the function made").clone();
        for _ in 0..3 {
            let call = maker.call(&Scope::default(), &function, None, 1);
            let shown = Node::of(
                Text,
                &format!("({} #)", function.result.shower()),
                vec![call],
            );
            program.lines.push(shown);
        }
    }
    if maker.percent(50) {
        let (definition, lines) = maker.effectful();
        program.definitions.push(definition);
        program.lines.extend(lines);
    }
    program
}
