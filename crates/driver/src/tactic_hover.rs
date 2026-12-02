//! The hover on a proof tactic's keyword (`rewrite`, `arithmetic`, `cases`,
//! …) and on the words that mean something only inside a `rewrite`
//! (`repeatedly`, `at`, `<-`): a short hint of what it does and when to
//! reach for it (SW-5548).
//!
//! The texts are in one table, [`TACTICS`], the single source for the hover
//! and for any later completion docs. Like `operator_hover`, this reads the
//! editor's tokens, since the syntax tree does not keep a keyword's token,
//! and it answers only where no name's hover did, so a lemma passed to
//! `rewrite` still shows its own.

use stitchwort_syntax::{SourceMap, Tok, Token, lex_recovering};

use crate::at::{Hover, offset_at, position_at};

/// A proof keyword: the word, what it does, and the guide section that
/// teaches it.
pub struct Tactic {
    pub word: &'static str,
    pub text: &'static str,
    pub guide: &'static str,
}

/// Every keyword the lexer knows that is part of writing a proof or
/// stating what a definition hides or needs, with its hint. The words
/// match `stitchwort_syntax::keywords()`; the keywords that are not here
/// are listed in [`NOT_TACTICS`], so a new keyword has to be put in one.
pub const TACTICS: &[Tactic] = &[
    Tactic {
        word: "algebra",
        text: "Proves an equation that holds by the laws of `+` and `*` (`x * y = y * x`, multiplying out brackets): it multiplies both sides out, collects like terms and checks that they match. `algebra [h]` also uses the equation `h`. For sums and comparisons, `arithmetic` is enough.",
        guide: "chapter 10, \"Algebra: `algebra`\"",
    },
    Tactic {
        word: "arithmetic",
        text: "Proves a fact about linear arithmetic on `Nat` and `Int` (`+`, `-`, comparisons, multiplication, division and remainder by a constant), using every fact in scope: `theorem roomForOne ∀ (x y: Nat) (before: x < y) (limit: y ≤ 10): x + 1 ≤ 10 := arithmetic`. `arithmetic [p, q]` adds the facts `p` and `q`.",
        guide: "chapter 10, \"Arithmetic: `arithmetic`\"",
    },
    Tactic {
        word: "byFacts",
        text: "Proves a goal from the facts in scope, with no splitting: it takes every fact apart (an `∧` into its sides, a record of proofs into its fields), splits the goal the same way, and closes each part by computing, by a fact, or by applying a fact or a lemma you list: `byFacts [lessTrans]`. When a case split is what's needed, use `cases`.",
        guide: "chapter 10, \"From the facts: `byFacts`\"",
    },
    Tactic {
        word: "byWalking",
        text: "Proves a statement about effectful code, such as a parser, by following the code: at each call it uses the lemma you list in brackets (or one registered with `@[walk]`), at each `match` it takes the cases. `byWalking [lemmas] then t` proves what is left with `t`.",
        guide: "chapter 10, \"Walking effectful code: `byWalking`\"",
    },
    Tactic {
        word: "calc",
        text: "Writes a proof as a chain of steps, each with its own justification, like a calculation on paper: `calc a`, then a line `_ = b := proof` for each step. The chain may mix `=`, `<=` and `<`; a step with no proof is proved by computing.",
        guide: "chapter 10, \"Rewriting and chains\"",
    },
    Tactic {
        word: "cases",
        text: "Proves a goal by splitting on whatever it is stuck on (a `Bool`, an `Option`, the test of an `if`) and closing each case by computation, a hypothesis, a contradiction or `arithmetic`. `cases then t` gives the proof `t` for a case it can't close itself.",
        guide: "chapter 10, \"Proof by cases: `cases`\"",
    },
    Tactic {
        word: "decreasing",
        text: "After a recursive function's result type, `decreasing e` names a number `e`, made from the parameters, that gets smaller at every recursive call, so the compiler can see the recursion ends. Each call needs a proof that it does; the compiler looks for one itself, with `arithmetic`.",
        guide: "chapter 7, \"When the argument isn't a part: `decreasing`\"",
    },
    Tactic {
        word: "opaque",
        text: "`opaque def f …` is checked and run like any definition, but other declarations see only its name and type, not its body, so a proof about a caller doesn't depend on how `f` is written. A declaration that needs the body says `unfolding f`.",
        guide: "chapter 10, \"Hiding a definition: `opaque`\"",
    },
    Tactic {
        word: "rewrite",
        text: "Rewrites the goal with an equation: `rewrite p then t` replaces the left side of `p: a = b` in the goal by `b`, then proves what is left with `t`; with no `then`, what is left must hold by computing. Several rules are applied in order: `rewrite Nat.mulOne (a + b), Nat.addComm a b`. `<-` goes right to left, `at h` rewrites a hypothesis, and `repeatedly [rules]` uses each rule wherever it fits.",
        guide: "chapter 10, \"Rewriting and chains\"",
    },
    Tactic {
        word: "unfolding",
        text: "After a declaration's type, `unfolding f, g` lets its body see the bodies of the `opaque` definitions `f` and `g`, which other declarations can't see into. It is for a theorem or another `opaque def`.",
        guide: "chapter 10, \"Hiding a definition: `opaque`\"",
    },
];

/// The hints for the words `rewrite` gives a meaning to where it takes
/// rules and a target.
const REWRITE_WORDS: &[Tactic] = &[
    Tactic {
        word: "at",
        text: "`rewrite … at h` rewrites the hypothesis named after it instead of the goal.",
        guide: "chapter 10, \"Rewriting and chains\"",
    },
    Tactic {
        word: "repeatedly",
        text: "`rewrite repeatedly [rules]` uses each rule wherever it fits, in turn, in the order listed, until none fits, and then closes what is left by computing or by a hypothesis. There is no default set of rules: it uses the ones listed.",
        guide: "chapter 10, \"Rewriting and chains\"",
    },
    Tactic {
        word: "<-",
        text: "`<- p` in a `rewrite` uses the equation `p` from right to left: it replaces the right side by the left.",
        guide: "chapter 10, \"Rewriting and chains\"",
    },
];

/// The keywords that are no part of writing a proof, so the table has no
/// hint for them. Every other keyword the lexer knows must be in
/// [`TACTICS`] (a test checks it).
pub const NOT_TACTICS: &[&str] = &[
    "ability",
    "def",
    "else",
    "exists",
    "export",
    "for",
    "forall",
    "handle",
    "if",
    "import",
    "in",
    "include",
    "instance",
    "interface",
    "let",
    "match",
    "namespace",
    "return",
    "test",
    "then",
    "theorem",
    "type",
    "where",
    "with",
];

fn markdown_of(tactic: &Tactic) -> String {
    format!("{}\n\nGuide: {}.", tactic.text, tactic.guide)
}

/// Whether the token at `index` is in the rules or target of a `rewrite`:
/// its keyword is found going back through the line's tokens, with
/// brackets balanced, and no `then`, `:=` or declaration keyword between.
/// Returns the `rewrite`'s index.
fn rewrite_around(tokens: &[Token], index: usize) -> Option<usize> {
    let mut depth = 0usize;
    for j in (0..index).rev() {
        match &tokens[j].tok {
            Tok::RBracket | Tok::RParen | Tok::RBrace => depth += 1,
            Tok::LBracket | Tok::LParen | Tok::LBrace if depth > 0 => depth -= 1,
            // The `[` of `rewrite repeatedly [rules]` is the one bracket a
            // rule may be inside of.
            Tok::LBracket => {
                let word = j.checked_sub(1).map(|i| &tokens[i].tok);
                let rewrite = j
                    .checked_sub(2)
                    .filter(|&i| tokens[i].tok == Tok::KwRewrite);
                return match (word, rewrite) {
                    (Some(Tok::Lower(w)), Some(rewrite)) if w == "repeatedly" => Some(rewrite),
                    _ => None,
                };
            }
            Tok::LParen | Tok::LBrace => return None,
            _ if depth > 0 => {}
            Tok::KwRewrite => return Some(j),
            Tok::KwThen | Tok::ColonEq | Tok::KwDef | Tok::KwTheorem | Tok::KwTest | Tok::KwLet => {
                return None;
            }
            _ => {}
        }
    }
    None
}

/// If the token at `index` is `repeatedly`, `at` or `<-` meaning what it
/// does in a `rewrite`: the first and last token it is written with (`<-`
/// may be a `<` and a `-` together) and its entry in [`REWRITE_WORDS`].
fn rewrite_word(tokens: &[Token], index: usize) -> Option<(usize, usize, &'static Tactic)> {
    let token = tokens.get(index)?;
    match &token.tok {
        Tok::Lower(word) if word == "repeatedly" => {
            let rewrite = index
                .checked_sub(1)
                .filter(|&i| tokens[i].tok == Tok::KwRewrite)?;
            tokens
                .get(index + 1)
                .filter(|t| t.tok == Tok::LBracket)
                .map(|_| rewrite)?;
            Some((index, index, &REWRITE_WORDS[1]))
        }
        Tok::Lower(word) if word == "at" => {
            let rewrite = rewrite_around(tokens, index)?;
            // `rewrite at …` and `p.at` are names, and `at` ends a rule
            // only before its target.
            if rewrite + 1 == index
                || tokens[index - 1].tok == Tok::Dot
                || tokens.get(index + 1).is_none_or(|t| t.tok == Tok::KwThen)
            {
                return None;
            }
            Some((index, index, &REWRITE_WORDS[0]))
        }
        Tok::LeftArrow => {
            rewrite_around(tokens, index)?;
            Some((index, index, &REWRITE_WORDS[2]))
        }
        Tok::Lt => {
            // `<` and `-` written together, with nothing between.
            let minus = tokens.get(index + 1)?;
            if minus.tok != Tok::Minus || token.span.end != minus.span.start {
                return None;
            }
            rewrite_around(tokens, index)?;
            Some((index, index + 1, &REWRITE_WORDS[2]))
        }
        _ => None,
    }
}

/// The byte ranges of the words that are keywords only inside a `rewrite`
/// (`repeatedly`, `at`, `<-`), for the editor's colouring.
pub fn keyword_spans(text: &str) -> Vec<std::ops::Range<usize>> {
    let mut sources = SourceMap::new();
    let id = sources.add("tokens", "");
    let tokens = lex_recovering(id, text).tokens;
    (0..tokens.len())
        .filter_map(|i| rewrite_word(&tokens, i))
        .map(|(first, last, _)| tokens[first].span.start as usize..tokens[last].span.end as usize)
        .collect()
}

/// The hover for a cursor on a proof keyword, or on `at`, `repeatedly` or
/// `<-` of a `rewrite`, if it is on one.
pub fn hover_for(text: &str, line: u32, character: u32) -> Option<Hover> {
    let at = offset_at(text, line, character);
    let mut sources = SourceMap::new();
    let id = sources.add("hover", "");
    let tokens = lex_recovering(id, text).tokens;
    let mut index = tokens
        .iter()
        .position(|t| t.span.start as usize <= at && at < t.span.end as usize)?;
    // The `-` of a written `<-` hovers like the `<`.
    if tokens[index].tok == Tok::Minus && index > 0 && rewrite_word(&tokens, index - 1).is_some() {
        index -= 1;
    }
    let (first, last, tactic) = match rewrite_word(&tokens, index) {
        Some(found) => found,
        None => {
            let tok = &tokens[index].tok;
            let word = tok.keyword()?;
            (index, index, TACTICS.iter().find(|t| t.word == word)?)
        }
    };
    let (start_line, start_col) = position_at(text, tokens[first].span.start as usize);
    let (end_line, end_col) = position_at(text, tokens[last].span.end as usize);
    Some(Hover {
        range: [start_line, start_col, end_line, end_col],
        markdown: markdown_of(tactic),
    })
}

#[cfg(test)]
mod tests {
    use super::keyword_spans;

    fn words(text: &str) -> Vec<&str> {
        keyword_spans(text).into_iter().map(|r| &text[r]).collect()
    }

    #[test]
    fn the_words_are_keywords_only_in_a_rewrite() {
        let text = "rewrite repeatedly [p, <- q] then a\nrewrite <- p, q at h then t\n";
        assert_eq!(words(text), ["repeatedly", "<-", "<-", "at"]);
        let plain =
            "def f (at repeatedly: Nat): Nat := at + p.at + repeatedly\nrewrite at h then t\n";
        assert_eq!(words(plain), Vec::<&str>::new());
    }
}
