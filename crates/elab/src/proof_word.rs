//! `W-PATTERN-PROOF-WORD`: a variable of a pattern named `byComputing`
//! (SW-9359).
//!
//! `byComputing` is a name the language gives a meaning and no keyword, so in
//! a pattern it is a new variable, which matches anything. `match is with |
//! byComputing => …` reads as if it took the equation `is` apart, as matching
//! on a proof of equality does in some other languages, and does nothing. The
//! other proof words are keywords, which no pattern can be.

use stitchwort_syntax::ast::{Decl, Expr, Name};
use stitchwort_syntax::{Diagnostic, Span};

use crate::lint_guard_repeat::names_bound;
use crate::proof_chain::sub_expressions;

const WORD: &str = "byComputing";

/// The warnings for the patterns of arms in `equations`.
pub(crate) fn warnings(equations: &[Decl]) -> Vec<Diagnostic> {
    let mut at: Vec<Span> = Vec::new();
    let mut note = |names: Vec<&Name>| {
        at.extend(names.iter().filter(|n| n.text == WORD).map(|n| n.span));
    };
    let mut stack: Vec<&Expr> = Vec::new();
    for equation in equations {
        if let Decl::Equation {
            patterns,
            guard,
            rhs,
            arm,
            ..
        } = equation
        {
            // The header's parameters come first, and are all there is without
            // an arm.
            if let Some(own) = arm.and_then(|header| patterns.get(header..)) {
                note(names_bound(own));
            }
            stack.extend(guard.iter().map(|guard| &guard.cond));
            stack.extend(rhs.iter());
        }
    }
    while let Some(e) = stack.pop() {
        if let Expr::Match { alts, .. } = e {
            for alt in alts {
                note(names_bound(&alt.patterns));
            }
        }
        sub_expressions(e, &mut stack);
    }
    at.sort_by_key(|span| span.start);
    at.dedup();
    at.into_iter().map(warning).collect()
}

fn warning(at: Span) -> Diagnostic {
    Diagnostic::warning(
        "W-PATTERN-PROOF-WORD",
        format!("`{WORD}` is a new variable in this pattern, not the proof by computing"),
    )
    .with_label(at, "matches anything, and says nothing of it")
    .with_note(
        "a pattern doesn't take an equation apart: with the equation in scope, `cases` uses what \
         it says of the parts of its sides, and `rewrite` puts one side for the other",
    )
    .with_note("where a variable is meant, give it another name, or write `_`")
}
