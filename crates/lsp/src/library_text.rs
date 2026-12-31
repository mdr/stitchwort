//! A library file open with another text than the server's (SW-5372).
//!
//! The server reads the library once, as it starts, and everything it
//! knows by position in a library file is about that text. The editor may
//! have another one: the file was edited, or changed on disk by a pull,
//! since. Whether it has is decided here ([`changed`]), and so is what is
//! still said about such a file ([`of_open_text`]). A position is followed
//! from one text to the other through the lines they share, and a
//! declaration's name also through its lines being edited ([`Moves`]). A
//! note of a published error that points into such a file is followed the same
//! way, by the texts as they are when it is published. The outline of a
//! library file, changed or not, is read from its text ([`outline`]).

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

use lsp_types::Position;
use stitchwort_core::collections::HashMap;
use stitchwort_driver::live::{
    FileAnswers, LiveDiagnostic, LiveRef, Loc, OutlineItem, Place, shown_outline_of_library_text,
};

use super::source::Source;
#[cfg(target_family = "wasm")]
use super::wasm::FileUrl as _;
use super::{OUTLINE_STACK, library_uri, lock};

/// A range in no text.
const NOWHERE: [u32; 4] = [u32::MAX; 4];

/// The text of the library file `std` (`List/Toolkit.sw`, `core/Data.sw`)
/// that this server's answers are about.
fn built(std: &str) -> Option<&'static str> {
    let text = stitchwort_elab::std_text();
    if let Some((_, text)) = text.library.iter().find(|(path, _)| *path == std) {
        return Some(text);
    }
    let mut start = 0;
    for (path, len) in text.core_layout {
        if *path == std {
            return text.prelude.get(start..start + len);
        }
        start += len;
    }
    None
}

/// Whether `now` isn't the text of the library file `std` that this
/// server's positions in it are about.
pub(super) fn changed(std: &str, now: &str) -> bool {
    built(std).is_some_and(|built| built != now)
}

/// The lines a text shares with another, at its start and at its end. What
/// is said of the shared ones holds in both, on other lines at the end.
struct Shared {
    /// How many lines at the start are the same.
    head: u32,
    /// The first of the lines at the end that are the same, in the first
    /// text and in the second.
    tail: (u32, u32),
}

impl Shared {
    fn between(before: &str, now: &str) -> Shared {
        let before: Vec<&str> = before.split('\n').collect();
        let now: Vec<&str> = now.split('\n').collect();
        let same = |(a, b): &(&&str, &&str)| a == b;
        let head = before.iter().zip(&now).take_while(same).count();
        let tail = (before[head..].iter().rev())
            .zip(now[head..].iter().rev())
            .take_while(same)
            .count();
        let line = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
        Shared {
            head: line(head),
            tail: (line(before.len() - tail), line(now.len() - tail)),
        }
    }

    /// Where `range` of the first text is in the second, if all its lines are
    /// shared and nothing between them has changed.
    fn range(&self, [from, start, to, end]: [u32; 4]) -> Option<[u32; 4]> {
        let (before, now) = self.tail;
        if to < self.head {
            Some([from, start, to, end])
        } else if from >= before {
            Some([from - before + now, start, to - before + now, end])
        } else {
            None
        }
    }
}

/// What `known`, the answers for the server's text of the library file
/// `std`, says when the file's text is `now`: what it says of the lines the
/// two texts share, where `now` has them, and of the rest the types of the
/// functions named there, which are looked up by name, with no position.
pub(super) fn of_open_text(std: &str, known: &FileAnswers, now: &str) -> FileAnswers {
    let Some(moves) = Moves::of(std, now) else {
        return known.clone();
    };
    let shared = &moves.shared;
    let here = Place::Library(std.to_string());
    let placed = |r: &LiveRef| {
        let mut target = r.target.clone();
        if target.place == here {
            target.range = moves.range(target.range)?;
        }
        Some(LiveRef {
            range: shared.range(r.range)?,
            name_range: shared.range(r.name_range)?,
            target,
            ..r.clone()
        })
    };
    let by_name = |r: &LiveRef| {
        (r.kind != "local" && r.signature.is_some()).then(|| LiveRef {
            range: NOWHERE,
            name_range: NOWHERE,
            target: Loc {
                place: r.target.place.clone(),
                range: NOWHERE,
            },
            ..r.clone()
        })
    };
    let mut refs: Vec<LiveRef> = (known.refs.iter())
        .filter_map(|r| placed(r).or_else(|| by_name(r)))
        .collect();
    refs.sort_by_key(|r| r.range);
    // No outline: the checker keeps none for a library file, whose outline is
    // its text's ([`outline`]).
    FileAnswers {
        refs,
        operators: known.operators.iter().filter_map(placed).collect(),
        exprs: (known.exprs.iter())
            .filter_map(|(at, ty, unfolded)| {
                Some((shared.range(*at)?, ty.clone(), unfolded.clone()))
            })
            .collect(),
        read_as_lists: (known.read_as_lists.iter())
            .filter_map(|at| shared.range(*at))
            .collect(),
        names: known.names.clone(),
        ..Default::default()
    }
}

/// Where the server's text of the library file `std` has the position `at` of
/// the text `now`, if the two share its line.
pub(super) fn position_before(std: &str, now: &str, at: Position) -> Option<Position> {
    let Some(built) = built(std) else {
        return Some(at);
    };
    let shared = Shared::between(now, built);
    let [line, character, ..] = shared.range([at.line, at.character, at.line, at.character])?;
    Some(Position { line, character })
}

/// Where what is in the server's text of a library file is in another text
/// of it.
pub(super) struct Moves {
    shared: Shared,
    before: Outline,
    now: Outline,
}

/// The outline of a text, read when first asked for: a place on a line the
/// texts share needs none.
struct Outline {
    text: String,
    items: OnceCell<Vec<OutlineItem>>,
}

impl Outline {
    fn of(text: &str) -> Outline {
        Outline {
            text: text.to_string(),
            items: OnceCell::new(),
        }
    }

    fn items(&self) -> &[OutlineItem] {
        self.items.get_or_init(|| outline(&self.text))
    }
}

/// The texts of the library files open in the editor, by path under `std/`.
pub(super) type OpenTexts = Mutex<HashMap<String, String>>;

/// For each library file that a note of `diagnostics` points into and whose
/// text, open or on disk, isn't the server's: how the texts differ.
pub(super) fn noted<'d>(
    open: &OpenTexts,
    source: &dyn Source,
    diagnostics: impl Iterator<Item = &'d LiveDiagnostic>,
) -> BTreeMap<String, Moves> {
    let files: BTreeSet<&str> = diagnostics
        .flat_map(|d| d.labels.iter().skip(1))
        .filter_map(|(at, _)| match &at.place {
            Place::Library(std) => Some(std.as_str()),
            Place::Program(_) => None,
        })
        .collect();
    (files.into_iter())
        .filter_map(|std| {
            let open = lock(open).get(std).cloned();
            let on_disk = || source.read(&library_uri(std)?.to_file_path().ok()?);
            let moves = Moves::of(std, &open.or_else(on_disk)?)?;
            Some((std.to_string(), moves))
        })
        .collect()
}

/// The outline of the text of a library file.
pub(super) fn outline(text: &str) -> Vec<OutlineItem> {
    shown_outline_of_library_text(text, OUTLINE_STACK)
}

impl Moves {
    /// `None` if `now` is the server's text of `std`: nothing has moved.
    pub(super) fn of(std: &str, now: &str) -> Option<Moves> {
        let before = built(std).filter(|built| *built != now)?;
        Some(Moves {
            shared: Shared::between(before, now),
            before: Outline::of(before),
            now: Outline::of(now),
        })
    }

    /// Where a note about `range` of the server's text points now: there
    /// ([`Moves::range`]), or where its line has changed, at the name of the
    /// declaration it is in, if that is still there.
    pub(super) fn note(&self, range: [u32; 4]) -> Option<[u32; 4]> {
        self.range(range).or_else(|| {
            let [line, column, ..] = range;
            let holds = |item: &&OutlineItem| {
                let [l1, c1, l2, c2] = item.full_range;
                item.parent.is_none() && (l1, c1) <= (line, column) && (line, column) < (l2, c2)
            };
            self.declaration_at(self.before.items().iter().find(holds)?.range)
        })
    }

    /// Where `range` of the server's text is now: on a line the texts share,
    /// or the name of a declaration that is still there.
    pub(super) fn range(&self, range: [u32; 4]) -> Option<[u32; 4]> {
        (self.shared.range(range)).or_else(|| self.declaration_at(range))
    }

    fn declaration_at(&self, range: [u32; 4]) -> Option<[u32; 4]> {
        let (before, now) = (self.before.items(), self.now.items());
        let item = before.iter().find(|item| item.range == range)?;
        // Of several alike (instances, say), the one as far down the list.
        let alike = |other: &&OutlineItem| other.name == item.name && other.kind == item.kind;
        let nth = (before.iter().filter(alike)).position(|other| other.range == range)?;
        Some(now.iter().filter(alike).nth(nth)?.range)
    }

    /// Where the declaration with the full name `name` is now.
    pub(super) fn named(&self, name: &str) -> Option<[u32; 4]> {
        Some(
            self.now
                .items()
                .iter()
                .find(|item| item.name == name)?
                .range,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_range_is_followed_through_the_lines_two_texts_share() {
        let shared = Shared::between("a\nb\nc\nd", "a\nnew\nnewer\nc\nd");
        assert_eq!(shared.range([0, 1, 0, 2]), Some([0, 1, 0, 2]));
        assert_eq!(shared.range([1, 0, 1, 1]), None);
        assert_eq!(shared.range([2, 0, 3, 1]), Some([3, 0, 4, 1]));
        assert_eq!(shared.range([0, 0, 2, 1]), None);
        // Lines put between two that stay, and taken out again: a line that
        // is there twice is shared once.
        let shared = Shared::between("a\nb", "a\nb\nb");
        assert_eq!(shared.range([1, 0, 1, 1]), Some([1, 0, 1, 1]));
        let shared = Shared::between("a\nx\nx\nb", "a\nx\nb");
        assert_eq!(shared.range([0, 0, 3, 1]), None);
        assert_eq!(shared.range([2, 0, 2, 1]), None);
        assert_eq!(shared.range([3, 0, 3, 1]), Some([2, 0, 2, 1]));
    }
}
