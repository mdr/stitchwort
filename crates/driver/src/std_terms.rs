//! The old terms of library declarations, across processes (SW-5348).
//!
//! `stitchwort lint --std --fix` tries each fix on an edited copy of the
//! library, which a child process reads: a process reads the library only
//! once, so the child that reads the copy has no old terms to ask the
//! kernel about. Another child reads the library as it was and
//! [`dump`]s the terms of the declarations whose hash moved; the one
//! reading the copy [`judge`]s each against its new declaration, as the
//! project trial does for `Promise::Convertible`: the same type, and a
//! body convertible with the old one's (data types: the same terms outside
//! proofs). A conversion that runs out of steps is "not convertible".

use std::collections::BTreeMap;

use serde_json::{Value, json};

use crate::driver::Session;
use crate::live::term_diff::{self, DataTerms, DeclTerms, NewIds};

/// The terms of the declarations `names` (full names) in the library
/// `session` has loaded, and of those under them (`Std.List.f.%match1` is
/// under `Std.List.f`: a declaration's hash covers the helpers it
/// generates), as JSON for [`judge`]. A name it doesn't have is left out.
pub fn dump(session: &Session, names: &[String]) -> Value {
    let g = &session.elab.ev();
    let lifted = session.elab.lifted_helpers();
    let ids = NewIds::of(g, lifted.clone());
    let wanted: std::collections::BTreeSet<&str> = names.iter().map(String::as_str).collect();
    let is_wanted = |name: &str| {
        wanted.contains(name)
            || name
                .match_indices('.')
                .any(|(at, _)| wanted.contains(&name[..at]))
    };
    let mut out = serde_json::Map::new();
    for (i, def) in g.env.defs().iter().enumerate() {
        let name = def.path().to_string();
        let name = name.as_str();
        if is_wanted(name) && ids.def(name) == Some(i) {
            out.insert(
                name.to_string(),
                json!({"def": DeclTerms::of(g, &lifted, i).wire()}),
            );
        }
    }
    for (i, data) in g.env.datas().iter().enumerate() {
        let name = data.path().to_string();
        let name = name.as_str();
        if is_wanted(name) && ids.data(name) == Some(i) {
            out.insert(
                name.to_string(),
                json!({"data": DataTerms::of(g, stitchwort_core::DataId(i)).wire()}),
            );
        }
    }
    Value::Object(out)
}

/// For each declaration in `old` (from [`dump`]): whether the library
/// `session` has loaded has it up to conversion. A declaration the library
/// doesn't have, or an old one that can't be read, is not. The names whose
/// comparison ran out of steps are also returned: not known to differ.
pub fn judge(session: &Session, old: &Value) -> (BTreeMap<String, bool>, Vec<String>) {
    let g = &session.elab.ev();
    let ids = NewIds::of(g, session.elab.lifted_helpers());
    let limits = session.elab.options.limits;
    let Some(old) = old.as_object() else {
        return (BTreeMap::new(), Vec::new());
    };
    let ran_out = std::cell::RefCell::new(Vec::new());
    let verdicts = old
        .iter()
        .map(|(name, entry)| {
            let same = if let Some(terms) = entry.get("def") {
                match (DeclTerms::unwire(terms), ids.def(name)) {
                    (Some(old), Some(i)) => {
                        let def = &g.env.defs()[i];
                        let proof_result =
                            stitchwort_core::erase::proof_positions(g, stitchwort_core::DefId(i))
                                .is_some_and(|positions| positions.result);
                        match term_diff::convertible(
                            g,
                            &old,
                            def.ty(),
                            def.body().map(|body| body.as_ref()),
                            proof_result,
                            &ids,
                            limits,
                        ) {
                            term_diff::Verdict::Convertible => true,
                            term_diff::Verdict::NotConvertible => false,
                            term_diff::Verdict::RanOut => {
                                ran_out.borrow_mut().push(name.clone());
                                false
                            }
                        }
                    }
                    _ => false,
                }
            } else if let Some(terms) = entry.get("data") {
                match (DataTerms::unwire(terms), ids.data(name)) {
                    (Some(old), Some(i)) => {
                        term_diff::same_data(g, &old, stitchwort_core::DataId(i), &ids)
                    }
                    _ => false,
                }
            } else {
                false
            };
            (name.clone(), same)
        })
        .collect();
    (verdicts, ran_out.into_inner())
}
