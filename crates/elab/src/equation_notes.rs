//! What the compiler says about generated equations
//! (docs/proposals/function-equations.md §3.4, §7.3, §10): the error for an
//! equation name that no longer exists, and the note on a `rewrite` with an
//! arm equation whose left side the goal has already computed. The
//! equations themselves are made by `equations.rs`.

use crate::Global;
use stitchwort_core::{DefId, Term};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{self, Expr};

use crate::check::Ctx;

/// `E-UNKNOWN-NAME` for `f.eq9`, where `f` is a definition with no such
/// equation: arms are numbered, so adding or removing one renumbers the ones
/// after it, and proofs that name them stop checking (§10). The note says
/// which equations `f` has and where to see them.
pub(crate) fn unknown_equation(cx: &Ctx, name: &ast::Name) -> Option<Diagnostic> {
    let e = cx.e;
    let (owner, suffix) = crate::equations::reserved_suffix(&name.text)?;
    // A local variable called `f` is dot notation's, not a name.
    if cx.lookup(owner).is_some() || matches!(cx.local(owner), Ok(Some(_))) {
        return None;
    }
    let Some((Global::Def(f), _)) = e.named(owner) else {
        return None;
    };
    let def = e.kernel.def(*f);
    if def.theorem() || def.instance() || e.named(&name.text).is_some() {
        return None;
    }
    // `f.induct` of a definition that doesn't call itself.
    if suffix == "induct" {
        let written = def.name();
        if crate::equations::calls_itself(e, *f) {
            let why = (e.equation_skips_of(*f).rev())
                .find(|(_, s, _)| s == "induct")
                .map_or_else(
                    || {
                        "its induction principle wasn't generated, and the reason wasn't recorded"
                            .to_string()
                    },
                    |(_, _, why)| format!("its induction principle isn't generated: {why}"),
                );
            return Some(
                Diagnostic::error("E-UNKNOWN-NAME", format!("unknown name `{written}.induct`"))
                    .with_label(name.span, "no such induction principle")
                    .with_note(format!("`{written}` calls itself, but {why}")),
            );
        }
        return Some(
            Diagnostic::error("E-UNKNOWN-NAME", format!("unknown name `{written}.induct`"))
                .with_label(name.span, "no such induction principle")
                .with_note(format!(
                    "`{written}` doesn't call itself, so it has no `{written}.induct`: a proof \
                     about it splits as it does, with its equations (`stitchwort doc {written}` \
                     lists them)"
                )),
        );
    }
    // The equations are `f.eq1`, `f.eq2`, … (an `or` or a branch below an
    // arm has its arm's number), or `f.eq.ifTrue.…` for a definition whose
    // body is a guard.
    let prefix = format!("{}.eq", def.path());
    let written = def.name();
    let mut rests: Vec<String> = (e.kernel.env.def_ids())
        .filter_map(|id| {
            let d = e.kernel.def(id);
            let rest = d.path().strip_prefix(&prefix)?;
            let numbered = rest.chars().next().is_some_and(|c| c.is_ascii_digit());
            (d.theorem() && (numbered || rest.starts_with('.'))).then(|| rest.to_string())
        })
        .collect();
    rests.sort_unstable();
    rests.dedup();
    let arms: Vec<usize> = {
        let mut arms: Vec<usize> = rests
            .iter()
            .filter_map(|r| r.split('.').next()?.parse().ok())
            .collect();
        arms.sort_unstable();
        arms.dedup();
        arms
    };
    let numbered = !arms.is_empty() && rests.iter().all(|r| !r.starts_with('.'));
    let have = match (arms.first(), arms.last()) {
        _ if rests.is_empty() => {
            format!("`{written}` has no equations (it has no arms, or none could be stated)")
        }
        (Some(first), Some(last)) if numbered && first == last => {
            format!("`{written}` has the equation `{written}.eq{first}`")
        }
        (Some(first), Some(last)) if numbered => {
            format!("`{written}` has equations `{written}.eq{first}` to `{written}.eq{last}`")
        }
        _ => {
            let names: Vec<String> = rests.iter().map(|r| format!("`{written}.eq{r}`")).collect();
            if names.len() == 1 {
                format!("`{written}` has the equation {}", names[0])
            } else {
                format!("`{written}` has the equations {}", join_names(&names))
            }
        }
    };
    let numbering = if numbered {
        ": they are numbered by arm, so adding or removing an arm renumbers the ones after it"
    } else {
        ""
    };
    Some(
        Diagnostic::error(
            "E-UNKNOWN-NAME",
            format!("unknown name `{written}.{suffix}`"),
        )
        .with_label(name.span, "no such equation")
        .with_note(format!("{have}{numbering}"))
        .with_note(format!(
            "`stitchwort doc {written}` lists the equations of `{written}` and which \
                 weren't generated"
        )),
    )
}

/// The name of the generated equation a `rewrite` rule's proof starts with:
/// `f.eq2` (written as one name, or `f` and a field), applied or not.
pub(crate) fn rule_equation(proof: &Expr) -> Option<String> {
    match proof {
        Expr::App(head, _) | Expr::Bracketed(head, _) => rule_equation(head),
        Expr::Var(n) if crate::equations::is_equation_name(&n.text) => Some(n.text.clone()),
        Expr::Field(inner, field, _) => match &**inner {
            Expr::Var(owner)
                if crate::equations::is_equation_name(&format!("f.{}", field.text)) =>
            {
                Some(format!("{}.{}", owner.text, field.text))
            }
            _ => None,
        },
        _ => None,
    }
}

/// The note for an `E-REWRITE-NOTHING` whose rule is the generated equation
/// `equation` (§7.3): a call of an arm equation's function that computes in
/// the goal is already its computed form, so there is nothing to replace.
pub(crate) fn computed_equation_note(equation: &str) -> String {
    let owner = crate::equations::reserved_suffix(equation).map_or(equation, |(o, _)| o);
    format!(
        "`{equation}` is a generated equation for an arm of `{owner}`. A call that computes in \
         the goal (its arguments are constructors) is already its computed form, as the goal \
         shows above, so there is nothing for the equation to replace. Arm equations are for \
         calls that are stuck (on a variable, or in a `decreasing` or `opaque` definition): \
         `stitchwort doc {owner}` marks those `[stuck]`"
    )
}

/// The note for an `E-MATCH-MOTIVE`, `E-REWRITE-MOTIVE` or `E-REFL` whose
/// terms mention a lifted `match`'s helper (§3.4): the generated branch
/// equations that state its steps (`firstBig.eq2.true`), which is what
/// stepping through it by hand fails to do (§1.2). `None` if no helper is
/// mentioned or none of its branches has an equation.
pub(crate) fn branch_note(e: &crate::Elaborator, terms: &[&Term]) -> Option<String> {
    if e.only_tested() {
        return None;
    }
    let g = &e.ev();
    let mut helpers: Vec<DefId> = Vec::new();
    for t in terms {
        for (s, _) in t.subterms() {
            if let Term::Def(id) = s
                && g.def(*id).name().contains(".%match")
                && !helpers.contains(id)
            {
                helpers.push(*id);
            }
        }
    }
    let first = *helpers.first()?;
    let names: Vec<&str> = helpers.iter().map(|h| &**g.def(*h).name()).collect();
    let key = names.join(" ");
    // To the read recorder one question, which reads nothing else: the
    // theorems it reads one by one are the session's, more than the module
    // sees.
    crate::reads::note(|| crate::reads::Ask::BranchEquations(key), || [0; 32]);
    let found = crate::reads::unrecorded_unless(false, g.env, || {
        branch_equations(e, &names, g.env.def_count())
    });
    let owner = g.def(first).name().rsplit_once(".%match")?.0.to_string();
    let listed = match found.len() {
        0 => return None,
        1..=4 => quoted(&found).join(", "),
        n => format!("{}, … ({n} in all)", quoted(&found[..3]).join(", ")),
    };
    Some(format!(
        "the `match` inside `{owner}` has generated equations, one for each way through it: \
         {listed}, each under the hypothesis its branch is taken under; `stitchwort doc \
         {owner}` lists them"
    ))
}

fn quoted(names: &[String]) -> Vec<String> {
    names.iter().map(|n| format!("`{n}`")).collect()
}

/// The generated equations among the theorems before `below` that the
/// module sees ([`sees_equation`]) whose proofs go through a branch of one
/// of the lifted `match`es' helpers called `helpers`, by name in
/// declaration order, read without recording.
///
/// A branch uses the helper's equation for its alternative: the hidden
/// lemma `f.%match1.eq2`, or that equation inline, `(proof : … →
/// f.%match1 … = …)`. (Its statement may name the helper without stepping
/// through it: `(match …) || …`.)
fn branch_equations(e: &crate::Elaborator, helpers: &[&str], below: usize) -> Vec<String> {
    let g = &e.ev();
    let lemmas: Vec<String> = helpers.iter().map(|h| format!("{h}.eq")).collect();
    let is_lemma = |id: &DefId| {
        let name = g.def(*id).name();
        lemmas.iter().any(|n| name.starts_with(n.as_str()))
    };
    let states_helper = |ty: &Term| {
        let mut t = ty.strip_loc();
        while let Term::Pi(_, _, _, cod, _) = t {
            t = cod.strip_loc();
        }
        matches!(t, Term::Eq(_, lhs, _)
            if matches!(lhs.spine().0, Term::Def(id) if helpers.contains(&&**g.def(*id).name())))
    };
    let mut found = Vec::new();
    for id in g.env.def_ids().take(below) {
        let d = g.def(id);
        if !d.theorem() || d.name().contains('%') || !crate::equations::is_equation_name(d.name()) {
            continue;
        }
        let Some(body) = d.body() else { continue };
        if body.subterms().any(|(s, _)| match s {
            Term::Def(id) => is_lemma(id),
            Term::Ann(_, ty) => states_helper(ty),
            _ => false,
        }) && sees_equation(e, id)
        {
            found.push(d.name().to_string());
        }
    }
    found
}

/// Whether the module sees generated equation `id`: one it can see
/// (`auto::visible`), and, if it is a library definition's, made on demand
/// by whichever module names it first, one that a check of the module
/// alone makes too (`ModuleState::equation_reach`), not only one that a
/// namespace it doesn't depend on happened to make first.
fn sees_equation(e: &crate::Elaborator, id: DefId) -> bool {
    if !crate::auto::visible(e, id) {
        return false;
    }
    let module = &e.unit.module;
    let Some(reach) = &module.equation_reach else {
        return true;
    };
    if id.0 >= module.first_def || id.0 < e.tables.prelude_defs {
        return true;
    }
    let path = e.kernel.def(id).path();
    let Some((owner, _)) = crate::equations::reserved_suffix(path) else {
        return true;
    };
    let on_demand = e.tables.equations_done.iter().any(|k| k == owner);
    !on_demand || reach.contains(owner)
}

/// The answer to [`crate::reads::Ask::BranchEquations`] `key` from the
/// definitions before `below`: [`branch_equations`]' names.
pub(crate) fn branch_equations_answer(e: &crate::Elaborator, key: &str, below: usize) -> [u8; 32] {
    let helpers: Vec<&str> = key.split(' ').collect();
    let found = crate::reads::unrecorded_unless(false, &e.kernel.env, || {
        branch_equations(e, &helpers, below)
    });
    crate::reads::answer_strs(found.iter().map(String::as_str))
}

fn join_names(names: &[String]) -> String {
    match names {
        [init @ .., last] if !init.is_empty() => format!("{} and {last}", init.join(", ")),
        _ => names.join(", "),
    }
}
