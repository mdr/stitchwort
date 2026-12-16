//! The unifier agrees with the kernel's conversion on values with no
//! unknowns. `unify_step` repeats `conv`'s rules, so a rule added to one
//! and not the other would show here (docs/reviews/code-review-elab-checking.md,
//! "tickets to file", 10; SW-1910).
//!
//! Corpus: the library's closed definitions. The fuzzers' corpus is program
//! text, which has no closed values until it is elaborated; the elaborated
//! core is that text's values, and is what the elaborator fuzzer's programs
//! are checked against. Each sampled definition gives its reference and its
//! type, as values in the empty environment, each with the type
//! it has (`conv` needs both sides to have one: docs/core.md, "Proof
//! irrelevance").
//!
//! Pairs of values of one type, drawn from a seeded generator: a value with
//! itself, with its normal form (quoted and evaluated again), and with
//! another value of its type. Both
//! functions answer each pair; a pair they answer differently, or where one
//! fails and the other doesn't, is a finding, printed with the values and
//! the seed.
//!
//! Variables: `SW_UNIFY_CONV_CASES` (pairs; default 20000) and
//! `SW_UNIFY_CONV_SEED` (default fixed; decimal or `0x...`).

use crate::check::quote_internal;
use stitchwort_core::value::{apply_icit, conv, eval, force};
use stitchwort_core::{DefId, Sort, Term, Value};

/// A closed value and the type it has.
struct Item {
    label: String,
    ty: Value,
    value: Value,
}

struct Rng(u64);

impl Rng {
    /// SplitMix64.
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn env_number(name: &str) -> Option<u64> {
    let text = std::env::var(name).ok()?;
    let text = text.trim();
    match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok(),
        None => text.parse().ok(),
    }
}

/// The answer of one function on a pair: yes, no, or a resource error.
fn show(answer: &stitchwort_core::budget::Result<bool>) -> String {
    match answer {
        Ok(b) => b.to_string(),
        Err(e) => format!("error {e:?}"),
    }
}

/// A term as text, cut short: a finding's values can be large.
fn text_of(e: &crate::Elaborator, v: &Value) -> String {
    let g = e.unifier();
    let text = match quote_internal(&g, 0, v) {
        Ok(t) => format!("{t:?}"),
        Err(err) => format!("<unquotable: {err:?}>"),
    };
    text.chars().take(600).collect()
}

fn items(e: &crate::Elaborator, rng: &mut Rng, wanted: usize) -> Vec<Item> {
    let g = e.unifier();
    let ids: Vec<DefId> = g.env.def_ids().collect();
    let mut out = Vec::new();
    for _ in 0..wanted {
        let id = ids[rng.below(ids.len())];
        let def = g.env.def(id);
        let name = def.path().to_string();
        let ty = def.ty_value().clone();
        let sort = Value::Sort(Sort::Type(0));
        if let Ok(v) = eval(&g, &[], &Term::Def(id)) {
            out.push(Item {
                label: format!("{name} (reference)"),
                ty: ty.clone(),
                value: v,
            });
        }
        if let Ok(v) = eval(&g, &[], def.ty()) {
            out.push(Item {
                label: format!("{name} (its type)"),
                ty: sort,
                value: v,
            });
        }
    }
    // Applications: a function of the pool to an argument of the pool that
    // has its domain's type, so the result's type is the codomain at it.
    // Two rounds, so that results can be applied again.
    for _ in 0..2 {
        let start = out.len();
        for _ in 0..wanted {
            let f = &out[rng.below(start)];
            let Ok(Value::Pi(_, icit, dom, closure, _)) = force(&g, f.ty.clone()) else {
                continue;
            };
            let args: Vec<usize> = (0..start)
                .filter(|&i| conv(&g, 0, &dom, &out[i].ty).unwrap_or(false))
                .collect();
            if args.is_empty() {
                continue;
            }
            let arg = &out[args[rng.below(args.len())]];
            let label = format!("({}) ({})", f.label, arg.label);
            let (Ok(ty), Ok(value)) = (
                closure.apply(&g, arg.value.clone()),
                apply_icit(&g, f.value.clone(), arg.value.clone(), icit),
            ) else {
                continue;
            };
            let item = Item { label, ty, value };
            out.push(item);
        }
    }
    out
}

#[test]
fn unify_agrees_with_conv_on_closed_values() {
    let cases = env_number("SW_UNIFY_CONV_CASES").unwrap_or(20000) as usize;
    let seed = env_number("SW_UNIFY_CONV_SEED").unwrap_or(0x5eed_1910);
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || run(cases, seed))
        .expect("a thread")
        .join()
        .expect("the test passes");
}

fn run(cases: usize, seed: u64) {
    let mut sources = stitchwort_syntax::SourceMap::new();
    let file = sources.add("<prelude>", crate::prelude());
    let module = stitchwort_syntax::parse_module(file, crate::prelude()).expect("the core parses");
    let mut e = crate::Elaborator::test_elaborator();
    e.unit.loading_prelude = true;
    let errors = e
        .elaborate_module(&module)
        .into_iter()
        .filter(|d| d.severity == stitchwort_syntax::Severity::Error)
        .count();
    assert_eq!(errors, 0, "the core checks");
    e.finish_core(crate::prelude()).expect("a complete core");
    e.unit.loading_prelude = false;

    let mut rng = Rng(seed);
    let g = &e.unifier();
    let pool = items(&e, &mut rng, 400);
    // Items whose types convert are one group: the pairs are drawn within
    // a group.
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut leaders: Vec<usize> = Vec::new();
    for (i, item) in pool.iter().enumerate() {
        let mut home = None;
        for (k, &l) in leaders.iter().enumerate() {
            if conv(g, 0, &pool[l].ty, &item.ty).unwrap_or(false) {
                home = Some(k);
                break;
            }
        }
        match home {
            Some(k) => groups[k].push(i),
            None => {
                leaders.push(i);
                groups.push(vec![i]);
            }
        }
    }
    let groups: Vec<&Vec<usize>> = groups.iter().collect();
    println!(
        "unify_vs_conv: seed {seed:#x}, {} values in {} type groups, {cases} pairs",
        pool.len(),
        groups.len()
    );

    let (mut yes, mut no, mut skipped) = (0usize, 0usize, 0usize);
    let mut findings: Vec<String> = Vec::new();
    for case in 0..cases {
        let a = &pool[rng.below(pool.len())];
        let group = groups
            .iter()
            .find(|gr| gr.iter().any(|&i| std::ptr::eq(&pool[i], a)))
            .expect("in a group");
        let (kind, b_value, b_label) = match rng.below(4) {
            0 => ("itself", a.value.clone(), a.label.clone()),
            1 => {
                let nf = quote_internal(g, 0, &a.value).and_then(|t| eval(g, &[], &t));
                match nf {
                    Ok(v) => ("its normal form", v, format!("nf({})", a.label)),
                    Err(_) => {
                        skipped += 1;
                        continue;
                    }
                }
            }
            _ => {
                let b = &pool[group[rng.below(group.len())]];
                ("a neighbour", b.value.clone(), b.label.clone())
            }
        };
        let by_conv = conv(g, 0, &a.value, &b_value);
        let by_unify = crate::unify::unify(g, 0, &a.value, &b_value);
        if by_conv.is_err() || by_unify.is_err() {
            if show(&by_conv) != show(&by_unify) && (by_conv.is_ok() || by_unify.is_ok()) {
                findings.push(format!(
                    "case {case} ({kind}): conv {}, unify {}\n  a = {}\n  b = {}",
                    show(&by_conv),
                    show(&by_unify),
                    a.label,
                    b_label,
                ));
            } else {
                skipped += 1;
            }
            continue;
        }
        let (c, u) = (by_conv.unwrap(), by_unify.unwrap());
        if c != u {
            findings.push(format!(
                "case {case} ({kind}): conv {c}, unify {u}\n  a = {} : {}\n  b = {}\n  a value: {}\n  b value: {}",
                a.label,
                text_of(&e, &a.ty),
                b_label,
                text_of(&e, &a.value),
                text_of(&e, &b_value),
            ));
        }
        if c {
            yes += 1;
        } else {
            no += 1;
        }
    }
    println!(
        "unify_vs_conv: {yes} convertible, {no} not, {skipped} skipped (resource errors), {} disagreements",
        findings.len()
    );
    assert!(
        findings.is_empty(),
        "unify and conv disagree (SW_UNIFY_CONV_SEED={seed:#x} SW_UNIFY_CONV_CASES={cases} reproduces):\n{}",
        findings
            .iter()
            .take(10)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}
