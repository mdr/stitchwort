//! The constructor cells the runtime makes itself, rather than a program's
//! `Con`: replies of `IO`, natives' options, lists and pairs,
//! and the effect runtime's nodes.
//!
//! Compiled code reads a cell's fields by position with no size check, and
//! the validator only ties the cells a *program* builds to their types. So
//! each shape here states its constructor and count of run-time fields
//! once. Lowering refuses a library that differs ([`crate::lower`]), the
//! builders below take their array sizes from the same constants, and the
//! `cells` test compares [`STD`] with the library's declarations and counts
//! the places that make cells without a builder.

use crate::ir::Shapes;
use crate::value::Value;

/// A constructor the runtime knows: the `index`th of `type_name`, with
/// `fields` run-time fields. One with no fields is a tag, not a cell.
#[derive(Clone, Copy, Debug)]
pub struct Ctor {
    pub type_name: &'static str,
    pub name: &'static str,
    pub index: usize,
    pub fields: usize,
}

const fn ctor(type_name: &'static str, name: &'static str, index: usize, fields: usize) -> Ctor {
    Ctor {
        type_name,
        name,
        index,
        fields,
    }
}

macro_rules! std_ctors {
    ($($name:ident: $($at:ident).+ = $type_name:literal $ctor_name:literal $index:literal $fields:literal;)*) => {
        $(pub const $name: Ctor = ctor($type_name, $ctor_name, $index, $fields);)*

        /// Each of the constants above, with its tag in [`Shapes`].
        pub const STD: &[(Ctor, fn(&Shapes) -> u32)] = &[$(($name, |s| s.$($at).+)),*];
    };
}

std_ctors! {
    FALSE: false_ = "Bool" "False" 0 0;
    TRUE: true_ = "Bool" "True" 1 0;
    NONE: none = "Option" "None" 0 0;
    SOME: some = "Option" "Some" 1 1;
    NIL: nil = "List" "Nil" 0 0;
    CONS: cons = "List" "Cons" 1 2;
    PAIR: pair = "Pair" "MkPair" 0 2;
    CHAR: char_ = "Char" "MkChar" 0 1;
    UNIT: unit = "Builtin.UnitType" "UnitValue" 0 0;
    DONE: done = "Effect.Comp" "Done" 0 1;
    CALL: call = "Effect.Comp" "Call" 1 2;
    LEFT: left = "Effect.Plus" "L" 0 1;
    RIGHT: right = "Effect.Plus" "R" 1 1;
    CONSOLE: console_record = "Console" "%mk" 0 4;
    WIRE_ABSENT: wire_absent = "Host.Wire" "Absent" 0 0;
    WIRE_NUMBER: wire_number = "Host.Wire" "Number" 1 1;
    WIRE_WORDS: wire_words = "Host.Wire" "Words" 2 1;
    WIRE_ITEMS: wire_items = "Host.Wire" "Items" 3 1;
    WIRE_BYTES: wire_bytes = "Host.Wire" "Bytes" 4 1;
}

/// `Ordering`'s tags, which the comparing natives make: it isn't in
/// [`Shapes`], as the natives are bound to its declaration by hash
/// ([`crate::natives`]).
pub const LT: Ctor = ctor("Ordering", "Less", 0, 0);
pub const EQ: Ctor = ctor("Ordering", "Equal", 1, 0);
pub const GT: Ctor = ctor("Ordering", "Greater", 2, 0);

/// The effect runtime's `Bind c k`: no type declares it, and no program
/// reads it ([`Shapes::bind_node`]).
pub const BIND_NODE_FIELDS: usize = 2;

pub(crate) fn some(s: &Shapes, value: Value) -> Value {
    Value::data::<{ SOME.fields }>(s.some, [value])
}

pub(crate) fn cons(s: &Shapes, head: Value, tail: Value) -> Value {
    Value::data::<{ CONS.fields }>(s.cons, [head, tail])
}

pub(crate) fn pair(s: &Shapes, first: Value, second: Value) -> Value {
    Value::data::<{ PAIR.fields }>(s.pair, [first, second])
}

pub(crate) fn char_cell(s: &Shapes, code: u64) -> Value {
    Value::data::<{ CHAR.fields }>(s.char_, [Value::Nat(code)])
}

pub(crate) fn done(s: &Shapes, value: Value) -> Value {
    Value::data::<{ DONE.fields }>(s.done, [value])
}

pub(crate) fn call(s: &Shapes, operation: Value, rest: Value) -> Value {
    Value::data::<{ CALL.fields }>(s.call, [operation, rest])
}

pub(crate) fn bind_node(s: &Shapes, inner: Value, k: Value) -> Value {
    Value::data::<BIND_NODE_FIELDS>(s.bind_node, [inner, k])
}

pub(crate) fn console(s: &Shapes, fields: [Value; CONSOLE.fields]) -> Value {
    Value::data(s.console_record, fields)
}

pub(crate) fn wire_number(s: &Shapes, value: Value) -> Value {
    Value::data::<{ WIRE_NUMBER.fields }>(s.wire_number, [value])
}

pub(crate) fn wire_words(s: &Shapes, text: Value) -> Value {
    Value::data::<{ WIRE_WORDS.fields }>(s.wire_words, [text])
}

pub(crate) fn wire_items(s: &Shapes, items: Value) -> Value {
    Value::data::<{ WIRE_ITEMS.fields }>(s.wire_items, [items])
}

pub(crate) fn wire_bytes(s: &Shapes, bytes: Value) -> Value {
    Value::data::<{ WIRE_BYTES.fields }>(s.wire_bytes, [bytes])
}
