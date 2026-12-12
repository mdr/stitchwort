//! `L-LENGTH-IN-LOOP`: the length of a list that a recursive function hands
//! on changed, or of a `foldLeft`'s accumulator, taken inside the step. The
//! length walks the whole list, so each step costs the list's size so far and
//! the loop is quadratic; carrying the count down is linear
//! (docs/guide/11-running-and-shipping.md, "Two quiet quadratic traps").
//!
//! Syntactic and narrow: the length is `x.length` or `List.length x` (the
//! library's) of a name, and it lies inside an argument of a recursive call
//! that passes that same name on as something other than itself, or inside a
//! `foldLeft` step's body, of its first parameter. A length taken in a base
//! case, or of a parameter the recursion leaves as it is, is not the trap.

use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::Expr;

use crate::Elaborator;
use crate::lint::{LENGTH_IN_LOOP, Site, call_parts, result_is_prop, strip_brackets};
use crate::proof_chain::sub_expressions;

impl Elaborator {
    pub(crate) fn length_in_loop(&self, site: &Site, bodies: &[&Expr]) -> Vec<Diagnostic> {
        if site.theorem
            || site.test
            || site.instance
            || site.signature.is_some_and(result_is_prop)
            || bodies.is_empty()
        {
            return Vec::new();
        }
        // The explicit parameters, in the order a call gives them.
        let mut params: Vec<&str> = Vec::new();
        let mut ty = site.signature;
        while let Some(Expr::Pi {
            name,
            implicit,
            auto,
            cod,
            ..
        }) = ty
        {
            if !*implicit && !*auto {
                params.push(&name.text);
            }
            ty = Some(cod);
        }
        let mut spans = Vec::new();
        let mut stack: Vec<&Expr> = bodies.to_vec();
        let mut children = Vec::new();
        while let Some(expr) = stack.pop() {
            if matches!(expr, Expr::App(..)) {
                let (head, args) = call_parts(expr);
                if let Some(name) = site.name
                    && let Expr::Var(h) = head
                    && (h.text == name || name.ends_with(&format!(".{}", h.text)))
                {
                    self.lengths_in_recursive_call(&params, &args, &mut spans);
                }
                if self.is_fold_left(head)
                    && let Some(step) = args.last()
                    && let Expr::Lam(names, body, _) = strip_brackets(step)
                    && names.len() >= 2
                {
                    let mut found = Vec::new();
                    self.lengths_of(&names[0].text, body, &mut found);
                    spans.extend(found);
                }
            }
            children.clear();
            sub_expressions(expr, &mut children);
            stack.extend(children.iter().copied());
        }
        spans.sort_by_key(|s| (s.start, s.end));
        spans.dedup();
        spans
            .into_iter()
            .map(|span| {
                Diagnostic::hint(
                    LENGTH_IN_LOOP,
                    "this counts the whole list on every step of the loop, so the loop is quadratic",
                )
                .with_label(span, "walks the entire list each time")
                .with_note(
                    "carry the count down as an extra parameter (or count the accumulator once \
                     outside the loop); there is no quick fix, since where the count starts \
                     depends on the code",
                )
            })
            .collect()
    }

    fn is_fold_left(&self, head: &Expr) -> bool {
        match head {
            Expr::Field(_, field, _) => {
                field.text == "foldLeft" && self.field_is_library_def(field.span, "List.foldLeft")
            }
            Expr::Var(n) => {
                n.text.ends_with("foldLeft") && self.names_library_def(&n.text, "List.foldLeft")
            }
            _ => false,
        }
    }

    /// The lengths, in `args` of a recursive call, of a parameter the call
    /// changes.
    fn lengths_in_recursive_call(
        &self,
        params: &[&str],
        args: &[&Expr],
        spans: &mut Vec<stitchwort_syntax::Span>,
    ) {
        let positional: Vec<&&Expr> = args
            .iter()
            .filter(|a| !matches!(a, Expr::NamedArg(..)))
            .collect();
        for (i, param) in params.iter().enumerate() {
            let Some(arg) = positional.get(i) else { break };
            if matches!(strip_brackets(arg), Expr::Var(n) if n.text == *param) {
                continue;
            }
            for a in &positional {
                self.lengths_of(param, a, spans);
            }
        }
    }

    /// The `x.length` and `List.length x` of the name `x` inside `expr`.
    fn lengths_of(&self, x: &str, expr: &Expr, spans: &mut Vec<stitchwort_syntax::Span>) {
        let mut stack = vec![expr];
        let mut children = Vec::new();
        while let Some(e) = stack.pop() {
            match e {
                Expr::Field(recv, field, _)
                    if field.text == "length"
                        && matches!(strip_brackets(recv), Expr::Var(n) if n.text == x)
                        && self.field_is_library_def(field.span, "List.length") =>
                {
                    spans.push(e.span());
                }
                Expr::App(f, arg)
                    if matches!(&**f, Expr::Var(n) if n.text.ends_with("length")
                        && self.names_library_def(&n.text, "List.length"))
                        && matches!(strip_brackets(arg), Expr::Var(n) if n.text == x) =>
                {
                    spans.push(e.span());
                }
                _ => {}
            }
            children.clear();
            sub_expressions(e, &mut children);
            stack.extend(children.iter().copied());
        }
    }
}
