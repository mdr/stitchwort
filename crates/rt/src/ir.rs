//! The erased IR (docs/proposals/fast-runtime.md, stage 1): a checked
//! program with its types and proofs gone, ready to be run.
//!
//! - **Erased.** Types, proofs and the arguments for erased parameters are
//!   gone. Where an erased value must still be passed (to a function value,
//!   whose parameters are all kept), it's [`Expr::Erased`].
//! - **Globals.** Each definition a program uses is a [`Global`]: a function
//!   of its runtime parameters, a constant (no runtime parameters, computed
//!   when first used), or a native operation.
//! - **Saturated calls.** A call to a known global with all its runtime
//!   arguments is [`Expr::Call`] (or [`Expr::Prim`] for a native); with
//!   fewer, [`Expr::PartialApp`]; with more, an [`Expr::Apply`] of the call
//!   to the rest. Only calls of function values are [`Expr::Apply`], which
//!   handles too few or too many arguments at run time (eval/apply).
//! - **Closures.** Each lambda (consecutive lambdas together) is a
//!   [`Lambda`] with its parameters and the variables it captures, made by
//!   [`Expr::Closure`] from the slots of the frame that makes it.
//! - **Slots.** Variables are numbered slots of the current frame
//!   ([`Expr::Local`]): a function's or lambda's parameters first, then its
//!   local variables. A lambda reads what it captured as [`Expr::Captured`].
//! - **Matching.** A `match` is a switch on the constructor
//!   ([`Expr::Match`]), binding the fields a branch uses to slots. `Nat`,
//!   `Int` and `Text` are native values, matched as numbers and strings
//!   ([`MatchKind`]). `if` is [`Expr::If`].

use std::rc::Rc;

use num_bigint::BigInt;
use stitchwort_core::partial::Primitive;
use stitchwort_core::{BigUint, DataId, DefId, native};

use crate::effect::EffectOp;
use crate::natives::{ArrayNative, BytesNative, FloatPrim, IntNative, TextNative};

/// A slot of a frame.
pub type Slot = u32;

/// A global's index in [`Program::globals`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GlobalId(pub u32);

/// A lambda's index in [`Program::lambdas`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LambdaId(pub u32);

/// A data type's index in [`Program::types`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeId(pub u32);

/// The row a `main` is run in, which says how the runner takes apart an
/// operation that reaches it (`stitchwort_driver`'s `main_calls`). A
/// constructor is just its index at run time, so the shape of the row can't
/// be read off the operation itself.
///
/// It is `IO`, with `Fail` and `Files` if `main` may use them. A row lists
/// the library's abilities first, by name, then the core's (the elaborator
/// sorts a row by each ability's `order`, in `effect_type` of
/// `crates/elab/src/effects.rs`), so the row is
/// `Plus Fail (Plus Files (Plus IO NoOp))` with whichever of the first two
/// are missing left out: an operation is `L` of the first ability's, or `R`
/// of an operation of the rest of the row.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MainRow {
    /// `main` may fail: `Fail.stop msg` reaches the runner.
    pub fail: bool,
    /// `main` may use the disk: `Files`' operations reach the runner.
    pub files: bool,
}

impl MainRow {
    /// `{IO}`.
    pub const IO: MainRow = MainRow {
        fail: false,
        files: false,
    };
    /// `{Fail, IO}`.
    pub const FAIL_IO: MainRow = MainRow {
        fail: true,
        files: false,
    };

    /// Every row a `main` may have, in the order the driver tries them: the
    /// smallest first, so a `main` runs in the smallest row it fits.
    pub const ALL: [MainRow; 4] = [
        MainRow::IO,
        MainRow::FAIL_IO,
        MainRow {
            fail: false,
            files: true,
        },
        MainRow {
            fail: true,
            files: true,
        },
    ];

    /// The row as a byte, for the program's encodings: bit 0 for `Fail`,
    /// bit 1 for `Files`.
    pub fn tag(self) -> u8 {
        u8::from(self.fail) | (u8::from(self.files) << 1)
    }

    /// The row a [`MainRow::tag`] is of.
    pub fn from_tag(tag: u8) -> Option<MainRow> {
        (tag < 4).then_some(MainRow {
            fail: tag & 1 != 0,
            files: tag & 2 != 0,
        })
    }

    /// Its abilities, in the row's order, as `main`'s type names them.
    pub fn abilities(self) -> Vec<&'static str> {
        let mut names = Vec::new();
        if self.fail {
            names.push("Fail");
        }
        if self.files {
            names.push("Files");
        }
        names.push("IO");
        names
    }
}

/// Which ability of a [`MainRow`] an operation belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ability {
    Fail,
    Files,
    Io,
}

impl MainRow {
    /// The abilities of the row in its order: the operations of the `n`th
    /// (from 0) are `n` `R`s round an `L`.
    pub fn layout(self) -> impl Iterator<Item = Ability> {
        [
            self.fail.then_some(Ability::Fail),
            self.files.then_some(Ability::Files),
            Some(Ability::Io),
        ]
        .into_iter()
        .flatten()
    }
}

/// A lowered program: the globals and lambdas it uses, and what it runs.
pub struct Program {
    pub globals: Vec<Global>,
    pub lambdas: Vec<Lambda>,
    /// The data types whose values it builds or matches.
    pub types: Vec<TypeInfo>,
    /// What running the program computes: for a `main`, the partial
    /// computation `main ()` (a `Delay`) that the runner steps.
    pub entry: Body,
    /// The row of the operations `main ()` leaves to the runner.
    pub main_row: MainRow,
    /// The constructors the natives and the runner build and take apart.
    pub shapes: Shapes,
}

/// The constructors that natives build and the runner takes apart and
/// builds, as tags (a constructor's index in its type): found in the
/// checked program's prelude when it's lowered, each checked to have the
/// runtime fields the runtime expects. A constructor without runtime fields
/// is nullary at run time. `Ordering`'s
/// `LT`, `EQ`, `GT` are tags 0, 1, 2: the natives that build them are bound
/// to their prelude definitions by content hash ([`crate::natives`]).
#[derive(Clone, Copy, Debug)]
pub struct Shapes {
    /// `False`, `True`: no fields.
    pub false_: u32,
    pub true_: u32,
    /// `None`: no fields; `Some x`.
    pub none: u32,
    pub some: u32,
    /// `Nil`: no fields; `Cons x xs`.
    pub nil: u32,
    pub cons: u32,
    /// `MkPair a b`.
    pub pair: u32,
    /// `MkChar code` (its proof erased).
    pub char_: u32,
    /// The unit value: no fields.
    pub unit: u32,
    /// `Done x`, `Call op rest`.
    pub done: u32,
    pub call: u32,
    /// The effect runtime's `Bind c k` node, a computation programs never
    /// see ([`crate::effect`]): a tag that is neither `Done`'s nor `Call`'s.
    pub bind_node: u32,
    /// `Effects`' `Empty` (no runtime fields), the empty row; `u32::MAX` if
    /// the core doesn't have it.
    pub row_empty: u32,
    /// `L op`, `R op` of `Plus`.
    pub left: u32,
    pub right: u32,
    /// `Recur x`, a recursion request.
    pub recur: u32,
    /// `MkSigMap inject reply`.
    pub sig_map: u32,
    /// `IO`'s `%print text`, `%readLine u`, `%readAll u`, `%console u`,
    /// `%keysMode on`, `%readBytes u`, `%write text`, `%randomSeed u`,
    /// `%args u`, `%printError text`.
    pub print: u32,
    pub read_line: u32,
    pub read_all: u32,
    pub console: u32,
    pub keys_mode: u32,
    pub read_bytes: u32,
    pub write: u32,
    pub random_seed: u32,
    pub args: u32,
    pub print_error: u32,
    /// `IO`'s `%host (name, wire)`, and `Host.Wire`'s `Absent` (no
    /// fields), `Number value`, `Words text`, `Items items`, `Bytes bytes`:
    /// what [`crate::host::table`] is called through.
    pub host: u32,
    pub wire_absent: u32,
    pub wire_number: u32,
    pub wire_words: u32,
    pub wire_items: u32,
    pub wire_bytes: u32,
    /// 1 if a `Bytes` is a piece of a buffer in this program
    /// (`Value::Bytes`), 0 if it is its list of numbers, as when the
    /// library's `Bytes` isn't the declaration the buffer was written for
    /// ([`crate::natives::BYTES_DATA_HASH`]): which of the two the runner
    /// reads and builds for a `Host.Wire`'s `Bytes`.
    pub bytes_buffered: u32,
    /// `Console`'s one constructor, `IO.console`'s reply: four fields.
    pub console_record: u32,
    /// `Fail`'s `%stop msg`, if `Fail`'s library file has loaded;
    /// `u32::MAX` if not.
    pub stop: u32,
    /// `Files`' `%read path`, `%write (path, text)`, `%list path`,
    /// `%info path`, and what their replies are built from, if `Files`'
    /// library file has loaded; `u32::MAX` each if not.
    pub files: FileShapes,
}

/// The constructors of `Files`' operations and replies
/// (std/Files/Files.sw), as tags.
#[derive(Clone, Copy, Debug)]
pub struct FileShapes {
    pub read: u32,
    pub write: u32,
    pub list: u32,
    pub info: u32,
    /// `Result`'s `Ok x` and `Err e`.
    pub ok: u32,
    pub err: u32,
    /// `FileKind`'s `File`, `Folder`, `Other`: no fields.
    pub file: u32,
    pub folder: u32,
    pub other: u32,
    /// `Entry`'s and `FileInfo`'s one constructor: two fields each.
    pub entry: u32,
    pub info_record: u32,
    /// `FileError`'s constructors: `path` each, and `OtherError`'s message.
    pub not_found: u32,
    pub not_permitted: u32,
    pub not_a_file: u32,
    pub not_a_folder: u32,
    pub not_text: u32,
    pub other_error: u32,
}

impl FileShapes {
    /// For a program without `Files`.
    pub const NONE: FileShapes = FileShapes {
        read: u32::MAX,
        write: u32::MAX,
        list: u32::MAX,
        info: u32::MAX,
        ok: u32::MAX,
        err: u32::MAX,
        file: u32::MAX,
        folder: u32::MAX,
        other: u32::MAX,
        entry: u32::MAX,
        info_record: u32::MAX,
        not_found: u32::MAX,
        not_permitted: u32::MAX,
        not_a_file: u32::MAX,
        not_a_folder: u32::MAX,
        not_text: u32::MAX,
        other_error: u32::MAX,
    };
}

/// A body of code with its own frame.
#[derive(Clone, Debug)]
pub struct Body {
    /// How many slots its frame needs, parameters included.
    pub frame: u32,
    pub expr: Expr,
}

pub struct Global {
    /// The definition's full logical name, `Std.List.map`.
    pub name: Rc<str>,
    pub def: DefId,
    pub kind: GlobalKind,
    /// Its part in reuse across calls ([`crate::reuse`]).
    pub reuse: Reuse,
}

/// How a function takes part in reuse across calls ([`crate::reuse`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Reuse {
    #[default]
    None,
    /// The copies of this function that take a reuse token as one more
    /// argument, last: by the token's size (its constructor's runtime
    /// fields), in increasing order.
    Copies(Vec<(u32, GlobalId)>),
    /// A copy of function `of` whose last parameter is a reuse token for a
    /// constructor of `size` fields. No expression names it: the bytecode
    /// compiler calls it in place of `of` where it holds such a token.
    Copy { of: GlobalId, size: u32 },
    /// A copy of function `of`, with the same parameters and body, that
    /// borrows what `of` owns only because of some of its callers
    /// ([`crate::lend`]). No expression names it: borrowing calls it in
    /// place of `of` where the caller lends all of `params` (parameters'
    /// numbers, in increasing order).
    Lends { of: GlobalId, params: Vec<u32> },
}

pub enum GlobalKind {
    /// Takes `params` runtime arguments (at least one), in slots
    /// `0..params`.
    Function { params: u32, body: Body },
    /// Has no runtime parameters: computed when it's first used, and kept.
    Constant { body: Body },
    /// A native operation, as a value: what a reference to it, or a call
    /// with too few arguments, makes a function of.
    Native(PrimOp),
}

impl GlobalKind {
    /// How many runtime arguments a call passes.
    pub fn params(&self) -> u32 {
        match self {
            GlobalKind::Function { params, .. } => *params,
            GlobalKind::Constant { .. } => 0,
            GlobalKind::Native(op) => op.arity(),
        }
    }
}

/// The code of a closure. Its frame has its parameters in slots
/// `0..params`; what it captured is read with [`Expr::Captured`].
pub struct Lambda {
    pub params: u32,
    /// How many values it captures.
    pub captures: u32,
    pub body: Body,
    /// A handler's step lowered as one dispatch on the operation
    /// ([`crate::dispatch`]): named `…/dispatch` in profiles and printed
    /// IR.
    pub dispatch: bool,
    /// The definition (and its name) the lambda was written in, kept through
    /// every copy the optimiser makes, so profiles and twins name it after
    /// that definition and not the one a copy ended up in. `None` for
    /// lambdas made by hand and code outside a definition: they are named
    /// after the code that makes them.
    pub origin: Option<(DefId, Rc<str>)>,
}

/// A data type, for constructor names and field names.
pub struct TypeInfo {
    pub data: DataId,
    pub name: Rc<str>,
    /// A record: one constructor, matched without a tag test.
    pub record: bool,
    pub ctors: Vec<CtorInfo>,
}

pub struct CtorInfo {
    pub name: Rc<str>,
    /// The names of its runtime fields, in order: the erased ones are gone.
    pub fields: Vec<Rc<str>>,
    /// For each runtime field, whether its declared type is an enum (every
    /// constructor without runtime fields): what a layout that stores such
    /// fields as bytes could shrink (value census).
    #[cfg(feature = "value-census")]
    pub enum_fields: Vec<bool>,
}

#[derive(Clone, Debug)]
pub enum Expr {
    /// A slot of the current frame.
    Local(Slot),
    /// Value `i` that the current closure captured.
    Captured(u32),
    /// A global's value: a constant's value, or a function or native as a
    /// function value.
    Global(GlobalId),
    /// What stands for an erased value (a proof or a type) that must still
    /// be passed.
    Erased,
    Lit(Lit),
    /// `y => Done y`, the continuation of an operation or recursion request,
    /// as one value, so that the runner can tell a request in tail position.
    DoneK,
    /// A call of a global function (or constant) with all its runtime
    /// arguments.
    Call(GlobalId, Vec<Expr>),
    /// A native operation with all its arguments.
    Prim(PrimOp, Vec<Expr>),
    /// A global function with fewer than all its runtime arguments (at least
    /// one): a function value.
    PartialApp(GlobalId, Vec<Expr>),
    /// A function value applied to arguments (at least one).
    Apply(Box<Expr>, Vec<Expr>),
    /// A closure of a lambda, capturing these values.
    Closure(LambdaId, Vec<Expr>),
    /// A constructor with its runtime fields.
    Ctor(TypeId, u32, Vec<Expr>),
    /// `let slot = value; body`.
    Let(Slot, Box<Expr>, Box<Expr>),
    /// A switch on the constructor of `scrutinee` (a variable), one arm per
    /// constructor in order.
    Match(Box<Expr>, MatchKind, Vec<Arm>),
    /// `scrutinee` (a `Nat`) against numbers, in increasing order, or else
    /// the default.
    NumSwitch(Box<Expr>, Vec<(BigUint, Expr)>, Box<Expr>),
    /// A test of a `Bool`.
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// A branch no well-typed program reaches (an impossible case of an
    /// indexed family, or a match on a proposition without constructors).
    Unreachable,
}

/// What a [`Expr::Match`] takes apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchKind {
    /// A data type's constructors.
    Data(TypeId),
    /// A native `Nat`: `Zero`, or `Succ` with the number one less.
    Nat,
    /// A native `Int`: `OfNat n` if it isn't negative (`n` is the number),
    /// `NegSucc n` if it is (`n` is `-x - 1`).
    Int,
    /// A native `Text`: `MkText` with its characters as a `List Char`.
    Text,
}

/// One constructor's arm of a [`Expr::Match`].
#[derive(Clone, Debug)]
pub struct Arm {
    /// The constructor's index.
    pub ctor: u32,
    /// The runtime fields the body uses: the field's index among the
    /// runtime fields, and the slot it's bound to.
    pub fields: Vec<(u32, Slot)>,
    pub body: Expr,
}

#[derive(Clone, Debug)]
pub enum Lit {
    /// A `Nat`.
    Nat(BigUint),
    /// An `Int`.
    Int(BigInt),
    /// A `Text`.
    Text(Rc<str>),
    /// A `List Char`, stored compactly: a text literal's characters.
    Chars(Rc<str>),
    /// A `Float`, by its canonical bits.
    Float(u64),
}

/// A native operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrimOp {
    /// A kernel-native `Nat` operation (`stitchwort_core::native`); `Add`
    /// also builds `Succ`s around a number.
    Nat(native::Native),
    /// An `Int` operation; `NatToInt` is also `OfNat`.
    Int(IntNative),
    /// `NegSucc n`, which is `-n - 1`, for a native `Int`.
    NegSucc,
    /// `a == b` on native `Int`s, as a `Bool`: `holds (Int.decEq a b)`.
    IntEqual,
    /// `a == b` on native `Text`s, as a `Bool`: `holds (Text.decEq a b)`.
    TextEqual,
    /// A `Text` operation; `TextFromList` is also `MkText`, and
    /// `TextToList` takes it apart.
    Text(TextNative),
    /// One of `Delay`'s constants, building a partial computation that the
    /// runner steps (docs/proposals/partial.md §7.4).
    Delay(Primitive),
    /// A `Float` operation, where a `Float` is a native double.
    Float(FloatPrim),
    /// One of the effect runtime's natives, which replace the library's
    /// `bind`, `foldComp`, `translate` and `runPure` ([`crate::effect`]).
    /// They call functions, so the machine runs them on its frames.
    Effect(EffectOp),
    /// The cells of a call modulo a constructor ([`crate::trmc`]).
    Hole(HoleOp),
    /// An `Array` operation, where an array is a buffer (`Value::Array`);
    /// `FromList` is also the record's constructor, and `ToList` takes it
    /// apart. Those that [consume](ArrayNative::consumes) their array are
    /// given it by value.
    Array(ArrayNative),
    /// A `Bytes` operation, where a `Bytes` is a piece of a shared buffer
    /// (`Value::Bytes`).
    Bytes(BytesNative),
    /// `%tick()`, before each recursive call of partial code run as
    /// ordinary recursion ([`crate::direct`]): what the runner does on a
    /// recursion request. It stops the run inconclusively if the tick limit
    /// is reached, counts the tick, and starts a new stretch of steps.
    /// Its result is the unit value. Never dropped or moved: `validate`
    /// checks it is only ever a `let`'s value or in tail position.
    Tick,
    /// `%directEntry(g, index, table)`: function value `g`'s direct entry
    /// for a handler ([`crate::direct::handlers`], handler-removal.md
    /// §2.6): if `g` is a closure whose lambda `index` lists, or a function
    /// it lists, the twin `table` holds for it with `g`'s captures applied,
    /// as `Direct.Step`'s `Entry`; otherwise `NoEntry`.
    DirectEntry,
}

/// The operations on a chain of constructor cells that a loop links one
/// cell at a time. A cell with a hole is not visible to the program until
/// the loop has filled the hole and returned it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HoleOp {
    /// A new cell with one field, a hole: the head of a chain, which
    /// `Take` reads the chain back from.
    New,
    /// `Fill cell i v`: puts `v` in field `i` of `cell`, which is a hole.
    Fill,
    /// `Take cell`: field 0 of the head of a chain, the chain.
    Take,
}

impl HoleOp {
    pub const ALL: [HoleOp; 3] = [HoleOp::New, HoleOp::Fill, HoleOp::Take];
}

impl PrimOp {
    /// Whether it takes its first argument by value: the machine and native
    /// code move it in on its last use ([`ArrayNative::consumes`]).
    pub fn consumes(self) -> bool {
        matches!(self, PrimOp::Array(op) if op.consumes())
    }

    /// How many arguments it takes.
    pub fn arity(self) -> u32 {
        use native::Native;
        match self {
            PrimOp::Nat(Native::DivFuel) => 3,
            PrimOp::Nat(_) => 2,
            PrimOp::Int(op) => match op {
                IntNative::NatToInt
                | IntNative::IntNeg
                | IntNative::IntNatAbs
                | IntNative::IntAbs
                | IntNative::IntToNat
                | IntNative::IntToNatChecked
                | IntNative::IntSign
                | IntNative::IntToText
                | IntNative::TextToInt => 1,
                _ => 2,
            },
            PrimOp::NegSucc => 1,
            PrimOp::IntEqual | PrimOp::TextEqual => 2,
            PrimOp::Text(op) => match op {
                TextNative::TextToList
                | TextNative::TextFromList
                | TextNative::TextLength
                | TextNative::TextIsEmpty
                | TextNative::TextUncons
                | TextNative::TextTrim
                | TextNative::NatToText
                | TextNative::TextToNat
                | TextNative::TextConcat => 1,
                // `getLt`'s proof is erased.
                TextNative::TextGet | TextNative::TextGetLt => 2,
                TextNative::TextFold | TextNative::TextGetOr | TextNative::TextSlice => 3,
                _ => 2,
            },
            PrimOp::Delay(prim) => match prim {
                Primitive::Now | Primitive::Lift => 1,
                Primitive::BindD | Primitive::MapSig | Primitive::Pfix => 2,
                Primitive::FoldD => 3,
                Primitive::Delay => 0,
            },
            PrimOp::Float(op) => op.arity(),
            PrimOp::Effect(op) => op.arity(),
            PrimOp::Hole(op) => match op {
                HoleOp::New => 0,
                HoleOp::Fill => 3,
                HoleOp::Take => 1,
            },
            PrimOp::Array(op) => op.arity(),
            PrimOp::Bytes(op) => op.arity(),
            PrimOp::Tick => 0,
            PrimOp::DirectEntry => 3,
        }
    }

    /// Its name, as the pretty-printer shows it.
    pub fn name(self) -> String {
        match self {
            PrimOp::Nat(op) => op.name().to_string(),
            PrimOp::Int(op) => format!("{op:?}"),
            PrimOp::NegSucc => "NegSucc".into(),
            PrimOp::IntEqual => "IntEqual".into(),
            PrimOp::TextEqual => "TextEqual".into(),
            PrimOp::Text(op) => format!("{op:?}"),
            PrimOp::Delay(prim) => prim.name().to_string(),
            PrimOp::Float(op) => format!("Float{op:?}"),
            PrimOp::Effect(op) => format!("Effect{op:?}"),
            PrimOp::Hole(op) => format!("Hole{op:?}"),
            PrimOp::Array(op) => format!("Array{op:?}"),
            PrimOp::Bytes(op) => format!("Bytes{op:?}"),
            PrimOp::Tick => "tick".into(),
            PrimOp::DirectEntry => "directEntry".into(),
        }
    }
}
