//! The names the effects pre-pass has gone past
//! (docs/proposals/bound-names-perform.md).
//!
//! The pre-pass (`effects::may_perform_at`) walks an expression before it is
//! elaborated, so the names bound inside it, by a `let`, a `match`'s arm, a
//! lambda it calls or a local definition, aren't in the context. They are
//! kept here while the walk is past their binding, each with what is known
//! of it. A name found here is never looked up in the context or among the
//! globals: something there of the same name has nothing to do with it, and
//! whether a global is there depends on what else has been loaded.

use std::cell::RefCell;

use stitchwort_syntax::ast::{Expr, LocalDef, Pattern, Scrutinee};

use crate::check::Ctx;

/// What is known of a bound name.
#[derive(Clone)]
pub(crate) enum Known {
    /// It is another name: `let step := next`.
    Name(String),
    /// Applying it applies this: a lambda, or a call of a named function (a
    /// partial application when it is short of arguments).
    Value(Expr),
    /// A `let`'s value, of which nothing else is known. If it was a
    /// computation it has run, so the name alone performs nothing.
    Result,
    /// A proof, which performs nothing.
    Proof,
    /// Nothing.
    Unknown,
}

/// What judging a bound value has answered so far, as `(explicit arguments,
/// performs)`. Without it a chain of `let`s each using the last twice is
/// judged in time doubling with its length.
type Verdicts = Vec<(usize, bool)>;

thread_local! {
    /// The names gone past in the walk in progress, innermost last.
    static NAMES: RefCell<Vec<(String, Known, Verdicts)>> = const { RefCell::new(Vec::new()) };
}

/// Forgets, when dropped, the names gone past since it was made, so that a
/// walk's aren't seen by the walks after it.
pub(crate) struct Mark(usize);

impl Mark {
    pub(crate) fn new() -> Mark {
        Mark(NAMES.with_borrow(Vec::len))
    }
}

impl Drop for Mark {
    fn drop(&mut self) {
        NAMES.with_borrow_mut(|names| names.truncate(self.0));
    }
}

pub(crate) fn push(name: &str, known: Known) {
    NAMES.with_borrow_mut(|names| names.push((name.to_string(), known, Vec::new())));
}

/// Goes past `let name := value`.
pub(crate) fn push_let(name: &str, value: &Expr) {
    push(name, known_of(value));
}

/// Goes past an arm's `patterns`.
pub(crate) fn push_patterns(patterns: &[Pattern]) {
    let mut names = Vec::new();
    for pattern in patterns {
        crate::autobind::pattern_vars(pattern, &mut names);
    }
    for name in names {
        push(&name, Known::Unknown);
    }
}

/// Goes past the equations a `match` names, `h` in `match h: x with`.
pub(crate) fn push_equations(scrutinees: &[Scrutinee]) {
    for name in scrutinees.iter().filter_map(|s| s.name.as_ref()) {
        push(&name.text, Known::Proof);
    }
}

/// Goes past a block's local definitions.
pub(crate) fn push_definitions(defs: &[LocalDef]) {
    for def in defs {
        let (name, _, theorem, _) = crate::local::signature(def);
        let known = if theorem {
            Known::Proof
        } else {
            Known::Unknown
        };
        push(&name.text, known);
    }
}

/// What `value` says of a name bound to it, by its syntax alone.
fn known_of(value: &Expr) -> Known {
    let mut value = value;
    while let Expr::Bracketed(inner, _) = value {
        value = inner;
    }
    match value {
        Expr::Var(v) => Known::Name(v.text.clone()),
        Expr::Lam(..) | Expr::TypedLam(..) => Known::Value(value.clone()),
        Expr::App(..) => {
            let mut head = value;
            while let Expr::App(f, _) = head {
                head = f;
            }
            match head {
                Expr::Var(_) => Known::Value(value.clone()),
                _ => Known::Result,
            }
        }
        _ => Known::Result,
    }
}

/// What a name the walk meets stands for.
pub(crate) enum Stands {
    /// A name from outside the expression: itself, or the one it was bound
    /// to.
    For(Option<String>),
    /// What was bound, with its place in the list. The innermost binding
    /// decides, through the names bound to names.
    Bound(Known, usize),
}

/// Notes, for the memo, a read of a bound name that matters: it is asked
/// about again once it is in the context, where the answer may be another.
pub(crate) fn note_read(cx: &Ctx, name: &str) {
    crate::performs_memo::read(cx, name, true);
}

/// What `name` stands for. A caller whose answer depends on what a name is
/// bound to notes it ([`note_read`]).
pub(crate) fn stands_for(name: &str) -> Stands {
    NAMES.with_borrow(|names| {
        let mut current: Option<String> = None;
        let mut below = names.len();
        loop {
            let wanted = current.as_deref().unwrap_or(name);
            let Some(at) = names[..below].iter().rposition(|(n, ..)| n == wanted) else {
                return Stands::For(current);
            };
            match &names[at].1 {
                Known::Name(target) => {
                    current = Some(target.clone());
                    below = at;
                }
                known => return Stands::Bound(known.clone(), at),
            }
        }
    })
}

/// The name outside the expression that `name` stands for, or `None` if it is
/// bound inside to something else.
pub(crate) fn outside<'a>(cx: &Ctx, name: &'a str) -> Option<std::borrow::Cow<'a, str>> {
    match stands_for(name) {
        Stands::For(None) => Some(name.into()),
        Stands::For(Some(other)) => {
            note_read(cx, name);
            Some(other.into())
        }
        Stands::Bound(..) => {
            note_read(cx, name);
            None
        }
    }
}

/// `judge`, which judges the value bound at `at` given `explicit` arguments,
/// with only the names it could see in the list. Remembered.
///
/// A value's free names mean what they do where it is judged, except those
/// bound since.
pub(crate) fn verdict<E>(
    at: usize,
    explicit: usize,
    judge: impl FnOnce() -> Result<bool, E>,
) -> Result<bool, E> {
    let known = NAMES.with_borrow(|names| {
        (names[at].2.iter())
            .find(|(given, _)| *given == explicit)
            .map(|(_, performs)| *performs)
    });
    if let Some(performs) = known {
        return Ok(performs);
    }
    let since = NAMES.with_borrow_mut(|names| names.split_off(at));
    let performs = judge();
    NAMES.with_borrow_mut(|names| names.extend(since));
    let performs = performs?;
    NAMES.with_borrow_mut(|names| names[at].2.push((explicit, performs)));
    Ok(performs)
}
