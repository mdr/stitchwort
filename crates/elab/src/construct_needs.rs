//! What each piece of syntax needs from the standard library: one table,
//! read both when a module's references are noted while elaborating
//! (`note_library_use`, via the names `decl_refs` emits) and when the
//! library index and a module's library reach are built (`dependencies`,
//! `LibraryIndex`'s edges). A construct that needs library files without
//! naming them in the source is a row here, not a constant in each reader.

use stitchwort_syntax::Span;
use stitchwort_syntax::ast::Name;

/// A piece of syntax that needs library files it doesn't name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Construct {
    /// `x in c`, `a ⊆ b`.
    Membership,
    /// `a ∪ b`.
    Union,
    /// `a ∩ b`.
    Intersect,
    /// `a ..< b`, `a ..= b`.
    Range,
    /// A comprehension's generators.
    Generator,
    /// A `NonEmptyList` literal that starts with a spread.
    PrependList,
    /// A `NonEmptyList` literal of only spreads.
    AppendList,
    /// `let p <- e` on a receiver not known to be an `Option` or `Result`.
    Bind,
    /// An enumeration (its derived `T.after` and `T.before`).
    Enumeration,
}

/// One row: what a construct needs.
pub struct Row {
    pub construct: Construct,
    /// Library names the construct refers to, written nowhere: noted like
    /// any reference, so their files load, with the files those need.
    pub refers_to: &'static [&'static str],
    /// Library names whose files it loads besides, when its reader's
    /// condition holds (see each `Construct`'s use): a lemma file, say.
    pub also: &'static [&'static str],
    /// A program that uses the construct and nothing else of the library,
    /// for the test that the files in `refers_to` load.
    pub sample: &'static str,
}

/// Every construct, in one place.
pub const TABLE: &[Row] = &[
    Row {
        construct: Construct::Membership,
        refers_to: &[crate::membership::LIST_MEM, crate::membership::LIST_DEC_MEM],
        also: &[],
        sample: "import Std (List, Nat)\ndef t (n: Nat) (xs: List Nat): Nat := if n ∈ xs then 1 else 0\n",
    },
    Row {
        construct: Construct::Union,
        refers_to: &["Std.Union"],
        also: &[],
        sample: "import Std (Set, Nat, Union)\ndef t (a: Set Nat): Set Nat := a ∪ a\n",
    },
    Row {
        construct: Construct::Intersect,
        refers_to: &["Std.Intersect"],
        also: &[],
        sample: "import Std (Set, Nat, Intersect)\ndef t (a: Set Nat): Set Nat := a ∩ a\n",
    },
    // `Nat` and `Int` ranges: which depends on the ends' type. A program
    // that reaches `arithmetic`'s library (`auto` uses it where reached)
    // gets the `Int` range's lemmas, with which `arithmetic` reads
    // `x ∈ a ..< b` as its bounds; the range alone needs only
    // `Int/Range.sw`, kept light since every range loads it.
    Row {
        construct: Construct::Range,
        refers_to: &["Std.List.range", "Std.Int.range"],
        also: &["Std.Int.memRangeBounds"],
        sample: "import Std (List, Nat)\ndef t: List Nat := 0 ..< 3\n",
    },
    // A generator calls one of these, by `ast::generator_method`. The
    // `toList` a `NonEmptyList` source is read through needs nothing more:
    // it is in the file that defines the type.
    Row {
        construct: Construct::Generator,
        refers_to: &["Std.List.map", "Std.List.filterMap", "Std.List.flatMap"],
        also: &[],
        sample: "import Std (List, Nat)\ndef t: List Nat := [for x in [1, 2] => x]\n",
    },
    // Library files don't load these for a literal (a library file that
    // builds a `NonEmptyList` this way names the function itself): the
    // files are built on the list files.
    Row {
        construct: Construct::PrependList,
        refers_to: &["NonEmptyList.prependList"],
        also: &[],
        sample: "",
    },
    Row {
        construct: Construct::AppendList,
        refers_to: &["NonEmptyList.appendList"],
        also: &[],
        sample: "",
    },
    // `let p <- e` reads the type's `Monad` instance (`arrow_bind.rs`),
    // which `Monad`'s file declares for the library's types; `Option` and
    // `Result` are read directly.
    Row {
        construct: Construct::Bind,
        refers_to: &[],
        also: &["Std.Monad"],
        sample: "",
    },
    // An enumeration's derived `T.after` and `T.before` (`derive_index.rs`)
    // are proved with the cycle lemmas, which no source reference names.
    Row {
        construct: Construct::Enumeration,
        refers_to: &[],
        also: &["Std.Nat.cycleIndex"],
        sample: "",
    },
];

/// The row of `construct`.
pub fn row(construct: Construct) -> &'static Row {
    TABLE
        .iter()
        .find(|r| r.construct == construct)
        .expect("every construct has a row")
}

/// The names of `construct`'s `refers_to`, as the references `decl_refs`
/// emits for it.
pub(crate) fn names<const N: usize>(construct: Construct) -> [Name; N] {
    let row = row(construct);
    std::array::from_fn(|i| Name {
        text: row.refers_to[i].to_string(),
        span: Span::NOWHERE,
    })
}

/// The one name in `construct`'s `also`.
pub(crate) fn also(construct: Construct) -> &'static str {
    row(construct).also[0]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::module::{GENERATOR, MEMBERSHIP, RANGE, SET_OPERATORS};

    /// The statics `decl_refs` emits are the table's rows, in order.
    #[test]
    fn the_emitted_names_are_the_tables() {
        let text = |names: &[Name]| names.iter().map(|n| n.text.clone()).collect::<Vec<_>>();
        let rows = |c| {
            row(c)
                .refers_to
                .iter()
                .map(|s| s.to_string())
                .collect::<Vec<_>>()
        };
        assert_eq!(text(&*MEMBERSHIP), rows(Construct::Membership));
        assert_eq!(text(&*RANGE), rows(Construct::Range));
        assert_eq!(text(&*GENERATOR), rows(Construct::Generator));
        assert_eq!(
            text(&*SET_OPERATORS),
            [rows(Construct::Union), rows(Construct::Intersect)].concat()
        );
    }

    #[test]
    fn every_construct_has_one_row() {
        for r in TABLE {
            assert_eq!(
                TABLE.iter().filter(|o| o.construct == r.construct).count(),
                1
            );
        }
    }
}
