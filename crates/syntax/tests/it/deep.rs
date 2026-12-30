//! Input as long as the stack can't follow: the trees the parser builds in
//! a loop (comparison chains, list and tuple patterns), and freeing them,
//! mustn't recurse once per level (SW-1874).
//!
//! Each test runs on a thread with a small stack, so a recursive walk
//! over a few tens of thousands of levels overflows it, and a crash here
//! means a walk went back to recursing.

use std::sync::OnceLock;

use stitchwort_syntax::ast::{Expr, Name, Pattern};
use stitchwort_syntax::{SourceMap, Span, parse_expression_within};

/// Less than a recursive walk of the trees below needs: even the smallest
/// frame, 32 bytes, would take 1 MiB for 32,000 levels.
const SMALL_STACK: usize = 256 * 1024;

fn on_small_stack(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(test)
        .expect("a thread")
        .join()
        .expect("no crash or panic");
}

fn parse(text: &str) -> Expr {
    let mut sources = SourceMap::new();
    let file = sources.add("deep.sw", text);
    // The parser measures its own stack: the thread has `SMALL_STACK`.
    parse_expression_within(file, text, SMALL_STACK / 2).expect("parses")
}

#[test]
fn a_comparison_chain_of_100000_links_lowers_and_drops() {
    on_small_stack(|| {
        let chain = vec!["x"; 100_000].join(" < ");
        let expr = parse(&chain);
        assert!(matches!(expr, Expr::Binary(..)));
    });
}

#[test]
fn a_chain_with_computed_middles_lowers_and_drops() {
    on_small_stack(|| {
        let chain = vec!["f x"; 50_000].join(" <= ");
        let expr = parse(&chain);
        assert!(matches!(expr, Expr::Let { .. }));
    });
}

fn leaf() -> Pattern {
    Pattern::Wildcard(Span::NOWHERE)
}

fn name(text: &str) -> Name {
    Name {
        text: text.into(),
        span: Span::NOWHERE,
    }
}

/// `depth` patterns nested through `wrap`, the way each variant holds
/// patterns inside itself.
fn nest(depth: usize, wrap: impl Fn(Pattern) -> Pattern) -> Pattern {
    let mut pattern = leaf();
    for _ in 0..depth {
        pattern = wrap(pattern);
    }
    pattern
}

#[test]
fn deeply_nested_patterns_drop_without_recursing() {
    on_small_stack(|| {
        let at = Span::NOWHERE;
        let depth = 100_000;
        drop(nest(depth, |p| {
            Pattern::Cons(Box::new(leaf()), Box::new(p), at)
        }));
        drop(nest(depth, |p| {
            Pattern::Cons(Box::new(p), Box::new(leaf()), at)
        }));
        drop(nest(depth, |p| {
            Pattern::Tuple(Box::new(leaf()), Box::new(p), at)
        }));
        drop(nest(depth, |p| {
            Pattern::Ctor(name("C"), vec![leaf(), p], at)
        }));
        drop(nest(depth, |p| Pattern::Named(name("n"), Box::new(p), at)));
        drop(nest(depth, |p| Pattern::Or(vec![leaf(), p], at)));
        drop(nest(depth, |p| Pattern::Record {
            after: None,
            fields: vec![(name("f"), p)],
            rest: false,
            span: at,
        }));
        drop(nest(depth, |p| Pattern::Prefix {
            text: "a".into(),
            text_span: at,
            rest: Box::new(p),
            span: at,
            on_list: OnceLock::new(),
            on_text: OnceLock::new(),
        }));
    });
}

#[test]
fn a_comprehension_of_20000_generators_is_refused_or_lowers_without_crashing() {
    on_small_stack(|| {
        let generators = (0..20_000)
            .map(|i| format!("x{i} in xs"))
            .collect::<Vec<_>>()
            .join(", ");
        let text = format!("[for {generators} => 0]");
        let mut sources = SourceMap::new();
        let file = sources.add("deep.sw", &text);
        // Either answer will do: this one is that the lowering stops at
        // the stack's limit, as for nested brackets, rather than crashing it.
        let _ = parse_expression_within(file, &text, SMALL_STACK / 2);
    });
}

/// `text`, an expression of many levels, is parsed or refused: a level that
/// isn't measured overflows the small stack.
fn survives(text: String) {
    on_small_stack(move || {
        let mut sources = SourceMap::new();
        let file = sources.add("deep.sw", &text);
        let _ = parse_expression_within(file, &text, SMALL_STACK / 2);
    });
}

#[test]
fn a_section_of_100000_calls_is_refused_or_lowers_without_crashing() {
    survives(format!("(.f{} 1)", ".g()".repeat(100_000)));
}

/// `C { a = C { a = … } }`: the parser goes from a constructor's arguments
/// to its braces and back without reading a pattern between.
#[test]
fn constructor_braces_nested_20000_deep_are_refused_without_crashing() {
    let (open, close) = ("C { a = ".repeat(20_000), " }".repeat(20_000));
    survives(format!("(x => match x with | {open}y{close} => 1)"));
}

/// `n` levels of `open`, then `x`, then `n` of `close`, where `%` is the level.
fn nested(n: usize, open: &str, close: &str) -> String {
    let open: String = (0..n).map(|i| open.replace('%', &i.to_string())).collect();
    format!("{open}x{}", close.repeat(n))
}

/// `n` `match`es, each the last line of a block in the last one's arm.
fn nested_in_blocks(n: usize) -> String {
    let mut text = String::new();
    for i in 0..n {
        let indent = "    ".repeat(i);
        text += &format!("match f a{i} with\n{indent}  | None => {i}\n{indent}  | Some b{i} =>\n");
        text += &format!("{indent}    let c{i} := {i}\n{indent}    ");
    }
    text + "x"
}

/// The least stack, to 1 KiB, that `text` is read with: the parser has half
/// of it, and the lowering all.
fn stack_needed(text: &str) -> usize {
    let mut sources = SourceMap::new();
    let file = sources.add("deep.sw", text);
    let (mut no, mut yes) = (0, 4 << 20);
    while yes - no > 1024 {
        let mid = (no + yes) / 2;
        match parse_expression_within(file, text, mid) {
            Ok(_) => yes = mid,
            Err(_) => no = mid,
        }
    }
    yes
}

/// 40 nested `match`es: bare, in brackets, as clause lambdas, as handlers and
/// each last in a block of the last one's arm (SW-9231). They need 28, 99,
/// 103, 94 and 81 KiB; read through iterators, whose frames each hold an arm
/// or a line, they needed 193, 205, 218, 142 and 426. In brackets most of it is
/// the parser's, for the brackets.
#[test]
#[cfg_attr(debug_assertions, ignore = "a debug build's frames are larger")]
fn a_level_of_nested_matches_takes_little_stack() {
    let needed = |text: String, most: usize| {
        let kib = stack_needed(&text) >> 10;
        assert!(kib <= most, "{kib} KiB, over {most}, for {}…", &text[..40]);
    };
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(move || {
            let arms = "with | None => % | Some b% => ";
            needed(nested(40, &format!("match f a% {arms}"), ""), 48);
            needed(nested(40, &format!("(match f a% {arms}"), ")"), 120);
            needed(nested(40, "(match | None => % | Some b% => ", ")"), 124);
            needed(nested(40, "(handle f () with | return x => ", ")"), 116);
            needed(nested_in_blocks(40), 104);
        })
        .expect("a thread")
        .join()
        .expect("no crash or panic");
}
