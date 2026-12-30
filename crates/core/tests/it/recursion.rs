//! A static check for self-recursive functions with no stack guard:
//! docs/proposals/deep-input.md §6.2, SW-1966.
//!
//! It reads the source as text, not as a parser. A function's body is found by
//! brace matching. A call is `name(` for a free function, and `self.name(` or
//! `Self::name(` for a method; a call on another receiver is not counted. The
//! function passed by name as a value counts too: `map(name)`, `&name`,
//! `map(Self::name)`, `map(self::name)`. A bare `name` that a local of the same
//! name shadows, a field access (`x.name`), a binding (`let name = ...`) and a
//! struct field name do not count. Braces or calls inside strings and comments do not count,
//! while braces in a macro body are read as ordinary braces; a guard anywhere
//! in the body, even in a nested function, counts for the outer one. A
//! `// Depth:` (or doc `/// Depth:`) comment in the function or immediately
//! above it (past attributes) states a bound instead of a guard.
//!
//! A group of functions of one file that call each other in a ring (`a`
//! calls `b`, `b` calls `a`) needs a guard in every ring: the guarded
//! functions are taken out, and what still calls itself through others is
//! found. There a free call goes to a function outside any `impl`, and one on
//! `self` or `Self` to one of the same type's. Rings through two files are
//! missed.
//!
//! The allowlists below are to shrink: remove an entry when its function gains
//! a guard or a `// Depth:` reason. An entry says that nobody has shown how
//! deep the function goes, not that it is safe.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The crates SW-1966 scans: the proposal's findings are in these. Test
/// sources are not scanned.
const CRATES: &[&str] = &["syntax", "elab", "core", "driver"];

/// A guard is a call of one of these, or a `// Depth:` comment.
const GUARDS: &[&str] = &["nesting(", "deeper()", "exceeded()", "stack_exhausted()"];

/// This list only shrinks: remove an entry when its function gains a guard or a `// Depth:` reason.
const ALLOWED: &[&str] = &[
    "crates/core/src/check.rs:conv",
    "crates/core/src/check.rs:prop_mark",
    "crates/core/src/check.rs:quote",
    "crates/core/src/check.rs:stored_only",
    "crates/core/src/check.rs:why_not_nestable",
    "crates/core/src/float.rs:js_to_string",
    "crates/core/src/pretty.rs:defaulted",
    "crates/core/src/pretty.rs:go",
    "crates/core/src/pretty.rs:list_pieces",
    "crates/core/src/pretty.rs:map_tree_entries",
    "crates/core/src/pretty.rs:size",
    "crates/core/src/pretty.rs:within",
    "crates/core/src/reference.rs:compact_or_lazy",
    "crates/core/src/reference.rs:conv_in",
    "crates/core/src/reference.rs:eval",
    "crates/core/src/reference.rs:eval_tree",
    "crates/core/src/reference.rs:expand_term",
    "crates/core/src/reference.rs:force",
    "crates/core/src/reference.rs:number_view",
    "crates/core/src/reference.rs:quote",
    "crates/core/src/reference.rs:same_trees",
    "crates/core/src/reference.rs:type_at",
    "crates/core/src/reference.rs:unfold_uncounted",
    "crates/core/src/reference.rs:unfold_folded",
    "crates/core/src/reference.rs:validate_pi_marks",
    "crates/core/src/termination.rs:rebuilt",
    "crates/core/src/value.rs:bound_fields",
    "crates/core/src/value.rs:drop",
    "crates/core/src/value.rs:field_type",
    "crates/core/src/value.rs:quick",
    "crates/driver/src/counterexample.rs:tree",
    "crates/driver/src/fingerprint.rs:collect",
    "crates/driver/src/project.rs:walk",
    "crates/driver/src/search.rs:ambiguities",
    "crates/driver/src/search.rs:append_chain",
    "crates/driver/src/search.rs:numeric_group",
    "crates/elab/src/arm_display.rs:set",
    "crates/elab/src/arm_display.rs:set_facts",
    "crates/elab/src/arm_display.rs:tally",
    "crates/elab/src/auto.rs:take_apart",
    "crates/elab/src/autobind.rs:pattern_vars",
    "crates/elab/src/bind.rs:shape",
    "crates/elab/src/cache/dump.rs:dump_probe",
    "crates/elab/src/cache/mod.rs:probe",
    "crates/elab/src/cases.rs:by_parts_at",
    "crates/elab/src/cases.rs:case_value",
    "crates/elab/src/cases.rs:walk",
    "crates/elab/src/chain.rs:on_spine",
    "crates/elab/src/check/messages.rs:alias_notes",
    "crates/elab/src/check/checking.rs:check",
    "crates/elab/src/check/ctx.rs:eval",
    "crates/elab/src/check/apply.rs:fill_placeholder",
    "crates/elab/src/check/infer.rs:fresh_function_type_in",
    "crates/elab/src/check/apply.rs:head_before_placeholder",
    "crates/elab/src/check/checking.rs:if_h_condition",
    "crates/elab/src/check/infer.rs:infer_inner",
    "crates/elab/src/check/infer.rs:infer_value",
    "crates/elab/src/check/checking.rs:is_true_test",
    "crates/elab/src/check/apply.rs:proof_search",
    "crates/elab/src/check/ctx.rs:quote_folded",
    "crates/elab/src/check/ctx.rs:quote_internal",
    "crates/elab/src/check/ctx.rs:quote_or_written",
    "crates/elab/src/check/ctx.rs:quote_unfolded",
    "crates/elab/src/check.rs:same_value",
    "crates/elab/src/check/apply.rs:text",
    "crates/elab/src/check/checking.rs:tuple_parts",
    "crates/elab/src/check/ctx.rs:unify",
    "crates/elab/src/closing.rs:fill_premises",
    "crates/elab/src/counterexample/inputs.rs:compositions",
    "crates/elab/src/counterexample/inputs.rs:decidable_value",
    "crates/elab/src/counterexample/inputs.rs:proof",
    "crates/elab/src/counterexample/inputs.rs:random",
    "crates/elab/src/counterexample/inputs.rs:shown",
    "crates/elab/src/counterexample/inputs.rs:shrink",
    "crates/elab/src/counterexample/inputs.rs:size",
    "crates/elab/src/counterexample/inputs.rs:tier",
    "crates/elab/src/decreasing.rs:leaf_lambda",
    "crates/elab/src/decreasing/plain.rs:mark_tree",
    "crates/elab/src/decreasing/plain.rs:rebuild",
    "crates/elab/src/derive_induct.rs:classify",
    "crates/elab/src/derive_induct.rs:inst",
    "crates/elab/src/derive_induct.rs:map_pred",
    "crates/elab/src/derive_induct.rs:pred_levels",
    "crates/elab/src/derive_induct.rs:pred_term",
    "crates/elab/src/derive_induct.rs:preds_eq",
    "crates/elab/src/derive_induct.rs:sum",
    "crates/elab/src/dot.rs:dot_on_reading",
    "crates/elab/src/dot.rs:dotted",
    "crates/elab/src/dot.rs:helper_owner",
    "crates/elab/src/effects.rs:done_value",
    "crates/elab/src/effects.rs:run_scrutinees",
    "crates/elab/src/equation_notes.rs:rule_equation",
    "crates/elab/src/equations.rs:expand_one",
    "crates/elab/src/equations.rs:guard_terms",
    "crates/elab/src/equations.rs:match_pattern",
    "crates/elab/src/equations.rs:match_pv",
    "crates/elab/src/equations.rs:probe_body",
    "crates/elab/src/equations.rs:pv_in",
    "crates/elab/src/equations.rs:pv_of",
    "crates/elab/src/equations.rs:resolve",
    "crates/elab/src/equations.rs:same_but_proofs",
    "crates/elab/src/equations.rs:same_pv",
    "crates/elab/src/equations.rs:tail_split",
    "crates/elab/src/equations.rs:term",
    "crates/elab/src/equations.rs:test",
    "crates/elab/src/equations.rs:tuple",
    "crates/elab/src/equations.rs:tuple_ty",
    "crates/elab/src/equations.rs:unify",
    "crates/elab/src/equations/induct.rs:agrees",
    "crates/elab/src/equations/induct.rs:alt_descend",
    "crates/elab/src/equations/induct.rs:big_literal",
    "crates/elab/src/equations/induct.rs:bind",
    "crates/elab/src/equations/induct.rs:build",
    "crates/elab/src/equations/induct.rs:clash",
    "crates/elab/src/equations/induct.rs:find_places",
    "crates/elab/src/equations/induct.rs:helper_calls",
    "crates/elab/src/equations/induct.rs:induct_split",
    "crates/elab/src/equations/induct.rs:node_proof",
    "crates/elab/src/equations/induct.rs:node_term",
    "crates/elab/src/equations/induct.rs:parse_pat",
    "crates/elab/src/equations/induct.rs:pat_at",
    "crates/elab/src/equations/induct.rs:resolve",
    "crates/elab/src/equations/induct.rs:term",
    "crates/elab/src/equations/induct.rs:values",
    "crates/elab/src/facts.rs:fit",
    "crates/elab/src/facts.rs:split",
    "crates/elab/src/families.rs:leaf_spans",
    "crates/elab/src/goals.rs:loose_ctor",
    "crates/elab/src/interfaces.rs:specialise_in",
    "crates/elab/src/lib.rs:chosen_in",
    "crates/elab/src/lib.rs:eval",
    "crates/elab/src/lib.rs:first_absurd",
    "crates/elab/src/lib.rs:guard_chain_missing",
    "crates/elab/src/lib.rs:is_flat",
    "crates/elab/src/lib.rs:mark_text_gaps",
    "crates/elab/src/lib.rs:rest_of_text",
    "crates/elab/src/lib.rs:unfinished_use_of",
    "crates/elab/src/lib.rs:walk",
    "crates/elab/src/lib.rs:without_alternatives",
    "crates/elab/src/library/index_cache.rs:key",
    "crates/elab/src/lift.rs:in_helper",
    "crates/elab/src/logic.rs:conjunction_lhs",
    "crates/elab/src/logic.rs:equation_side",
    "crates/elab/src/matching/as_written.rs:agree",
    "crates/elab/src/matching/untouched.rs:rigid",
    "crates/elab/src/matching/untouched.rs:value",
    "crates/elab/src/membership.rs:written_range",
    "crates/elab/src/missing.rs:annotate_in",
    "crates/elab/src/missing.rs:collect",
    "crates/elab/src/missing.rs:diagnostic",
    "crates/elab/src/missing.rs:numbers",
    "crates/elab/src/missing.rs:show_column",
    "crates/elab/src/module.rs:pattern_binders",
    "crates/elab/src/named.rs:bind_missing",
    "crates/elab/src/nav.rs:pattern_binder_spans",
    "crates/elab/src/nav.rs:pattern_binders",
    "crates/elab/src/no_effect.rs:call_like",
    "crates/elab/src/no_effect.rs:named",
    "crates/elab/src/numbers.rs:first_parts",
    "crates/elab/src/omega/emit.rs:cert_term",
    "crates/elab/src/omega/emit.rs:used_inputs",
    "crates/elab/src/omega/mod.rs:go",
    "crates/elab/src/omega/prove.rs:prove_or",
    "crates/elab/src/omega/read.rs:read",
    "crates/elab/src/omega/split.rs:linear_split",
    "crates/elab/src/omega_search.rs:emit",
    "crates/elab/src/omega_search.rs:go",
    "crates/elab/src/omega_search.rs:write",
    "crates/elab/src/patlet.rs:opens_exists",
    "crates/elab/src/patlet.rs:projectable",
    "crates/elab/src/patlet.rs:proposition",
    "crates/elab/src/patlet.rs:simple",
    "crates/elab/src/probe.rs:arm_bodies_in",
    "crates/elab/src/probe.rs:has_hole",
    "crates/elab/src/probe.rs:instrument",
    "crates/elab/src/probe.rs:is_match",
    "crates/elab/src/probe.rs:path_to",
    "crates/elab/src/probe.rs:probe",
    "crates/elab/src/probe.rs:tree",
    "crates/elab/src/probe.rs:walk",
    "crates/elab/src/proof_chain.rs:is_trans",
    "crates/elab/src/queue.rs:go",
    "crates/elab/src/queue.rs:lambda",
    "crates/elab/src/queue.rs:syntax",
    "crates/elab/src/redundant.rs:arm_spans",
    "crates/elab/src/redundant.rs:redundant_alternatives",
    "crates/elab/src/redundant.rs:subsumes",
    "crates/elab/src/rewrite.rs:checks_against",
    "crates/elab/src/rewrite/repeatedly.rs:close_parts",
    "crates/elab/src/rewrite/repeatedly.rs:depth",
    "crates/elab/src/rewrite/repeatedly.rs:path",
    "crates/elab/src/rewrite/repeatedly.rs:render",
    "crates/elab/src/rewrite/under.rs:is_lambda",
    "crates/elab/src/ring.rs:split_fact",
    "crates/elab/src/saturate.rs:spine_args",
    "crates/elab/src/search.rs:split_conjunction",
    "crates/elab/src/shown.rs:walk",
    "crates/elab/src/std_dir.rs:collect",
    "crates/elab/src/unify/arguments.rs:eta_contract",
    "crates/elab/src/unify/calls.rs:blocked_within",
    "crates/elab/src/unify/calls.rs:stale_within",
    "crates/elab/src/unify/fold.rs:rigidly_mentions",
    "crates/elab/src/unify/fold.rs:type_fixed",
    "crates/elab/src/unify/solve.rs:rename_in",
    "crates/elab/src/unify/structure.rs:types_apart",
    "crates/elab/src/unify/zonk.rs:unannotate_let_heads",
    "crates/elab/src/unify/zonk.rs:zonk_changed",
    "crates/elab/src/walk/expand.rs:flatten",
    "crates/elab/src/walk/source.rs:code_lines",
    "crates/elab/src/walk/source.rs:performs",
    "crates/elab/src/walk/source.rs:statement_source",
    "crates/syntax/src/lower/binding.rs:exists_chain",
    "crates/syntax/src/lower/coverage.rs:bodies",
    "crates/syntax/src/lower/exprs.rs:chain",
    "crates/syntax/src/tree.rs:dump_node",
];

/// The functions in a group that call each other with no guard, by file. As
/// [`ALLOWED`], it only shrinks.
const GROUPED: &[(&str, &[&str])] = &[
    (
        "crates/core/src/check.rs",
        &[
            "not_positive",
            "not_positive_nested",
            "sort_of",
            "sort_of_stuck",
            "type_of_stuck",
        ],
    ),
    (
        "crates/core/src/pretty.rs",
        &["go", "print", "print_as", "typed_with_holes"],
    ),
    (
        "crates/core/src/reference.rs",
        &[
            "all_conv_but",
            "apply_closure",
            "apply_icit",
            "apply_spine",
            "call_pair_key",
            "charge_array_copy",
            "charge_copies",
            "conv",
            "conv_in",
            "conv_spines",
            "ends_equal",
            "eta",
            "eta_at_site",
            "eval",
            "eval_app",
            "eval_quot",
            "eval_tree",
            "folded_numbers_read",
            "force",
            "lift",
            "lift_leaf",
            "native_time",
            "number_view",
            "project",
            "quote",
            "quote_quot",
            "reread_sum",
            "rule_s",
            "same_trees",
            "scrutinee",
            "type_at",
            "unfold",
            "unfold_folded",
            "unfold_folded_head",
            "unfold_uncounted",
            "wrapped_lift_leaf",
        ],
    ),
    (
        "crates/core/src/value.rs",
        &[
            "alike",
            "apply_all",
            "apply_icit",
            "branch",
            "branch_asked",
            "call_in_number",
            "codomains",
            "conv_step",
            "conv_with",
            "ends_meet",
            "eta_fields",
            "eval",
            "eval_step",
            "field_type",
            "force",
            "force_call",
            "force_now",
            "force_or_ask",
            "force_solved",
            "forcing_for",
            "from_native",
            "identical_charged",
            "identical_within",
            "lazy_native",
            "matched_arg",
            "matches_at_once",
            "meet_in_evaluation",
            "one_shape",
            "parameter_type",
            "push_eta",
            "recurse",
            "reread_on",
            "reread_sum",
            "resume",
            "resume_rare",
            "run",
            "run_float",
            "run_native",
            "run_on",
            "same_closure",
            "same_spines",
            "same_stuck_trees",
            "same_trees_of",
            "same_trees_of_calls",
            "same_when_solved",
            "slot_type",
            "steps_through",
            "stuck_different",
            "stuck_same",
            "tree_scrutinee",
            "unfold",
            "unfold_folded",
            "unfold_folded_head",
            "unfold_now",
            "unfold_once",
            "unfold_unless_float",
            "walk_tree",
        ],
    ),
    (
        "crates/elab/src/auto.rs",
        &[
            "by_parts",
            "decide",
            "decide_as_written",
            "decide_from",
            "decide_listed_membership",
            "decide_range",
            "decide_unglued",
            "decision_as_written",
            "earlier_sides",
            "how_to_write",
            "instantiate",
            "lex_less",
            "lex_less_long",
            "prove",
            "prove_outstanding",
            "settle",
            "settled_as_written",
            "settled_with",
            "unrelated_hints",
        ],
    ),
    (
        "crates/elab/src/cases.rs",
        &[
            "apply_guarded",
            "goal_sides",
            "introduce",
            "named_rest",
            "node",
            "node_choice",
            "node_closers",
            "node_next",
            "open_exists",
            "open_parts",
            "substitute",
            "take_apart",
            "walk",
            "walk_spine",
            "walk_stuck_spine",
        ],
    ),
    ("crates/elab/src/check.rs", &["same_value", "same_values"]),
    (
        "crates/elab/src/check/apply.rs",
        &["apply_args_with_at", "apply_named_args"],
    ),
    (
        "crates/elab/src/check/checking.rs",
        &[
            "check_comp_value",
            "check_inner",
            "check_special",
            "check_value",
            "check_value_against",
            "ctor_fields_against",
            "ctor_reading",
            "lambda_at_non_function",
            "lambda_not_function",
            "non_empty_literal",
            "performing_special",
            "plain_or_run",
            "record_reading",
            "spreads_around_non_empty",
            "tuple_reading",
        ],
    ),
    (
        "crates/elab/src/check/compare.rs",
        &[
            "compare",
            "compare_as_is",
            "compare_named",
            "compared_aside",
            "proof_by_thunks",
            "record_by_arguments",
        ],
    ),
    (
        "crates/elab/src/check/infer.rs",
        &[
            "infer_app_with",
            "infer_ctor_fields",
            "infer_ctor_update",
            "infer_inner",
            "infer_named_fields",
            "infer_performing",
            "infer_plain_or_run",
            "infer_unusual_name_app",
            "infer_value",
        ],
    ),
    (
        "crates/elab/src/consume.rs",
        &["lambda_result", "lambda_round", "named_round", "passed_to"],
    ),
    (
        "crates/elab/src/counterexample/functions.rs",
        &["computations", "functions", "try_values_of", "values_of"],
    ),
    (
        "crates/elab/src/counterexample/inputs.rs",
        &[
            "data_plan",
            "map_plan",
            "plan",
            "products",
            "tier",
            "vec_plan",
        ],
    ),
    (
        "crates/elab/src/derive_induct.rs",
        &["all_of", "define_all", "inst"],
    ),
    (
        "crates/elab/src/dot.rs",
        &["find_in_view", "unknown_member", "unrun_or", "unrun_worded"],
    ),
    ("crates/elab/src/equations.rs", &["expand_one", "expand_or"]),
    (
        "crates/elab/src/equations/induct.rs",
        &["alt_sub", "induct_split"],
    ),
    (
        "crates/elab/src/facts.rs",
        &[
            "fit",
            "fit_after",
            "fit_by_shape",
            "fit_waiting",
            "split",
            "split_test",
        ],
    ),
    (
        "crates/elab/src/if_line.rs",
        &["behind_unread", "elaborate"],
    ),
    (
        "crates/elab/src/lint_guard_repeat.rs",
        &["guard_repeats", "guard_repeats_in_exprs"],
    ),
    (
        "crates/elab/src/matching/untouched.rs",
        &["closure", "spine", "value"],
    ),
    (
        "crates/elab/src/module.rs",
        &["dot_result_head", "receiver_head"],
    ),
    (
        "crates/elab/src/omega/explain.rs",
        &["atom_name", "remainder", "render", "render_parts"],
    ),
    (
        "crates/elab/src/omega/read.rs",
        &[
            "read",
            "read_bool",
            "read_logic",
            "read_negated",
            "read_not_both",
            "read_range_further",
        ],
    ),
    (
        "crates/elab/src/omega_search.rs",
        &["refute", "refute_from", "refute_with"],
    ),
    ("crates/elab/src/queue.rs", &["atom", "fields", "syntax"]),
    (
        "crates/elab/src/quot.rs",
        &["data_reaches", "def_reaches", "reaches"],
    ),
    (
        "crates/elab/src/rewrite.rs",
        &["carried", "kept_if", "proofs_carried", "visit"],
    ),
    (
        "crates/elab/src/scope.rs",
        &[
            "candidates",
            "resolve_short",
            "resolve_short_in",
            "visible_as",
            "visible_as_named",
        ],
    ),
    (
        "crates/elab/src/shown.rs",
        &["entries_difference", "walk", "walk_data"],
    ),
    (
        "crates/elab/src/time.rs",
        &[
            "app_cost",
            "cost_function",
            "method_call_cost",
            "method_cost",
            "named_cost_function",
        ],
    ),
    (
        "crates/elab/src/unify/fold.rs",
        &["ctor_type_fixed", "type_fixed"],
    ),
    (
        "crates/elab/src/unify/solve.rs",
        &[
            "abstract_once",
            "rename_call",
            "rename_in",
            "rename_meta",
            "rename_other",
            "rename_quot",
            "rename_under",
            "solve",
            "solve_abstracting",
        ],
    ),
    (
        "crates/elab/src/unify/structure.rs",
        &["ctor_type", "type_within"],
    ),
    (
        "crates/elab/src/unify/zonk.rs",
        &[
            "zonk_call",
            "zonk_cases",
            "zonk_changed",
            "zonk_in",
            "zonk_let",
            "zonk_lifted",
        ],
    ),
    (
        "crates/elab/src/walk/source.rs",
        &["code_lines", "then_lines"],
    ),
    ("crates/syntax/src/lexer.rs", &["lex_from", "scan_block"]),
];

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

fn find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn blank(out: &mut [u8], from: usize, to: usize) {
    for b in &mut out[from..to] {
        if *b != b'\n' {
            *b = b' ';
        }
    }
}

/// `text` with comments and the contents of strings and chars blanked out,
/// at the same byte offsets.
fn strip_code(text: &str) -> Vec<u8> {
    let b = text.as_bytes();
    let mut out = b.to_vec();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'/' && b.get(i + 1) == Some(&b'/') {
            let end = b[i..]
                .iter()
                .position(|&c| c == b'\n')
                .map_or(b.len(), |n| i + n);
            blank(&mut out, i, end);
            i = end;
            continue;
        }
        if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
            let mut depth = 1;
            let mut j = i + 2;
            while j < b.len() && depth > 0 {
                if b[j] == b'/' && b.get(j + 1) == Some(&b'*') {
                    depth += 1;
                    j += 2;
                } else if b[j] == b'*' && b.get(j + 1) == Some(&b'/') {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            blank(&mut out, i, j);
            i = j;
            continue;
        }
        if let Some((quote, hashes)) = raw_string_start(b, i) {
            let mut close = vec![b'"'];
            close.extend(std::iter::repeat_n(b'#', hashes));
            let end =
                find(&b[quote + 1..], &close).map_or(b.len(), |n| quote + 1 + n + close.len());
            blank(&mut out, i, end);
            i = end;
            continue;
        }
        if b[i] == b'"' {
            let mut j = i + 1;
            while j < b.len() {
                if b[j] == b'\\' {
                    j += 2;
                } else if b[j] == b'"' {
                    j += 1;
                    break;
                } else {
                    j += 1;
                }
            }
            blank(&mut out, i, j.min(b.len()));
            i = j;
            continue;
        }
        if b[i] == b'\'' {
            let end = if b.get(i + 1) == Some(&b'\\') {
                let mut j = i + 2;
                while j < b.len() && b[j] != b'\'' && b[j] != b'\n' {
                    if b[j] == b'\\' {
                        j += 1;
                    }
                    j += 1;
                }
                (j < b.len() && b[j] == b'\'').then_some(j + 1)
            } else if b.get(i + 2) == Some(&b'\'') {
                Some(i + 3)
            } else {
                None
            };
            if let Some(end) = end {
                blank(&mut out, i, end);
                i = end;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Where the string of a raw string starts, and its hash count, for `r"`,
/// `r#"`, `br##"` and the like at `i`.
fn raw_string_start(b: &[u8], i: usize) -> Option<(usize, usize)> {
    let mut j = i;
    if matches!(b.get(j), Some(b'b' | b'c')) {
        j += 1;
    }
    if b.get(j) != Some(&b'r') || (i > 0 && is_ident(b[i - 1])) {
        return None;
    }
    j += 1;
    let mut hashes = 0;
    while b.get(j) == Some(&b'#') {
        hashes += 1;
        j += 1;
    }
    (b.get(j) == Some(&b'"')).then_some((j, hashes))
}

fn matching_brace(code: &[u8], open: usize) -> Option<usize> {
    let mut depth = 0;
    for (i, &b) in code.iter().enumerate().skip(open) {
        match b {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// The `{` opening a function body, or `None` for a declaration ending in `;`.
fn body_open(code: &[u8], mut j: usize) -> Option<usize> {
    let (mut parens, mut brackets, mut angles) = (0usize, 0usize, 0usize);
    while let Some(&b) = code.get(j) {
        match b {
            b'(' => parens += 1,
            b')' => parens = parens.saturating_sub(1),
            b'[' => brackets += 1,
            b']' => brackets = brackets.saturating_sub(1),
            // The `>` of `->` is not the end of a generic list.
            b'<' if code.get(j.wrapping_sub(1)) != Some(&b'-') => angles += 1,
            b'>' if code.get(j.wrapping_sub(1)) != Some(&b'-') => {
                angles = angles.saturating_sub(1);
            }
            b'{' if parens == 0 && brackets == 0 && angles == 0 => return Some(j),
            b';' if parens == 0 && brackets == 0 && angles == 0 => return None,
            _ => {}
        }
        j += 1;
    }
    None
}

struct Function {
    name: String,
    start: usize,
    params: (usize, usize),
    body: (usize, usize),
}

fn functions(code: &[u8]) -> Vec<Function> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 2 <= code.len() {
        let is_fn = &code[i..i + 2] == b"fn"
            && (i == 0 || !is_ident(code[i - 1]))
            && (i + 2 == code.len() || !is_ident(code[i + 2]));
        if is_fn {
            let mut j = i + 2;
            while code.get(j).is_some_and(|&b| is_space(b)) {
                j += 1;
            }
            if code.get(j).is_some_and(|&b| is_ident_start(b)) {
                let name_start = j;
                while code.get(j).is_some_and(|&b| is_ident(b)) {
                    j += 1;
                }
                let name = std::str::from_utf8(&code[name_start..j])
                    .expect("a function name")
                    .to_string();
                if let Some(open) = body_open(code, j)
                    && let Some(close) = matching_brace(code, open)
                {
                    out.push(Function {
                        name,
                        start: i,
                        params: (j, open),
                        body: (open, close + 1),
                    });
                    i = j;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// The ranges of `#[cfg(test)] mod ... { ... }`, whose functions are tests.
fn test_ranges(code: &[u8]) -> Vec<(usize, usize)> {
    let needle = b"#[cfg(test)]";
    let mut ranges = Vec::new();
    let mut at = 0;
    while let Some(found) = find(&code[at..], needle) {
        let mut j = at + found + needle.len();
        loop {
            while code.get(j).is_some_and(|&b| is_space(b)) {
                j += 1;
            }
            if code.get(j) == Some(&b'#') && code.get(j + 1) == Some(&b'[') {
                let mut depth = 0;
                while j < code.len() {
                    match code[j] {
                        b'[' => depth += 1,
                        b']' => {
                            depth -= 1;
                            j += 1;
                            if depth == 0 {
                                break;
                            }
                            continue;
                        }
                        _ => {}
                    }
                    j += 1;
                }
                continue;
            }
            break;
        }
        if code.get(j..j + 3) == Some(b"mod") && code.get(j + 3).is_none_or(|&b| !is_ident(b)) {
            j += 3;
            while code.get(j).is_some_and(|&b| is_space(b)) {
                j += 1;
            }
            while code.get(j).is_some_and(|&b| is_ident(b)) {
                j += 1;
            }
            while code.get(j).is_some_and(|&b| b != b'{' && b != b';') {
                j += 1;
            }
            if code.get(j) == Some(&b'{')
                && let Some(close) = matching_brace(code, j)
            {
                ranges.push((at + found, close + 1));
                at = close + 1;
                continue;
            }
        }
        at = at + found + needle.len();
    }
    ranges
}

fn preceded_by_fn(code: &[u8], mut i: usize) -> bool {
    while i > 0 && is_space(code[i - 1]) {
        i -= 1;
    }
    i >= 2 && &code[i - 2..i] == b"fn" && (i == 2 || !is_ident(code[i - 3]))
}

/// Whether `word` is the identifier just before `end`, past whitespace.
fn preceded_by_word(code: &[u8], mut end: usize, word: &[u8]) -> bool {
    while end > 0 && is_space(code[end - 1]) {
        end -= 1;
    }
    if end < word.len() || &code[end - word.len()..end] != word {
        return false;
    }
    let before = end - word.len();
    before == 0 || !is_ident(code[before - 1])
}

/// Whether the occurrence at `i` is `self.name`, with any whitespace.
fn preceded_by_self_dot(code: &[u8], i: usize) -> bool {
    let mut j = i;
    while j > 0 && is_space(code[j - 1]) {
        j -= 1;
    }
    j > 0 && code[j - 1] == b'.' && preceded_by_word(code, j - 1, b"self")
}

/// Whether the occurrence at `i` is `Self::name` or `self::name`, with any
/// whitespace.
fn preceded_by_self_path(code: &[u8], i: usize) -> bool {
    let mut j = i;
    while j > 0 && is_space(code[j - 1]) {
        j -= 1;
    }
    j >= 2
        && &code[j - 2..j] == b"::"
        && (preceded_by_word(code, j - 2, b"Self") || preceded_by_word(code, j - 2, b"self"))
}

fn calls_itself(code: &[u8], body: (usize, usize), name: &str) -> bool {
    calls(code, body, name, true) || calls(code, body, name, false)
}

/// Whether `body` calls the free function `name`, or with `free` false the
/// method `name` of `self` or `Self`.
fn calls(code: &[u8], body: (usize, usize), name: &str, free_calls: bool) -> bool {
    let needle = name.as_bytes();
    let (start, end) = body;
    let mut i = start;
    while i + needle.len() <= end {
        if &code[i..i + needle.len()] == needle
            && (i == 0 || !is_ident(code[i - 1]))
            && (i + needle.len() == code.len() || !is_ident(code[i + needle.len()]))
        {
            let mut before = i;
            while before > 0 && is_space(code[before - 1]) {
                before -= 1;
            }
            let free = !matches!(code.get(before.wrapping_sub(1)), Some(b'.' | b':'));
            let method = preceded_by_self_dot(code, i) || preceded_by_self_path(code, i);
            let mut j = i + needle.len();
            while j < end && is_space(code[j]) {
                j += 1;
            }
            if code.get(j..j + 2) == Some(b"::") {
                j += 2;
                while j < end && is_space(code[j]) {
                    j += 1;
                }
                if code.get(j) == Some(&b'<') {
                    let mut angles = 0;
                    while j < end {
                        match code[j] {
                            b'<' => angles += 1,
                            b'>' => {
                                angles -= 1;
                                if angles == 0 {
                                    j += 1;
                                    break;
                                }
                            }
                            _ => {}
                        }
                        j += 1;
                    }
                    while j < end && is_space(code[j]) {
                        j += 1;
                    }
                }
            }
            let counts = if free_calls { free } else { method };
            if counts && code.get(j) == Some(&b'(') && !preceded_by_fn(code, i) {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether `word` occurs in `code` as a whole identifier.
fn has_word(code: &[u8], word: &[u8]) -> bool {
    let mut i = 0;
    while i + word.len() <= code.len() {
        if &code[i..i + word.len()] == word
            && (i == 0 || !is_ident(code[i - 1]))
            && (i + word.len() == code.len() || !is_ident(code[i + word.len()]))
        {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the `|` at `i` opens a closure's parameter list, judged by what
/// precedes it; otherwise it is a bitwise or.
fn starts_closure(code: &[u8], i: usize) -> bool {
    let mut j = i;
    while j > 0 && is_space(code[j - 1]) {
        j -= 1;
    }
    j == 0
        || matches!(
            code[j - 1],
            b'(' | b',' | b'=' | b'>' | b'{' | b';' | b'[' | b'|'
        )
}

/// Whether the pattern in `code[from..]` binds `name`, read up to a
/// top-level `=` (a `let`) or the `in` of a `for`.
fn pattern_binds(code: &[u8], from: usize, end: usize, needle: &[u8], for_loop: bool) -> bool {
    let (mut parens, mut brackets, mut braces) = (0usize, 0usize, 0usize);
    let mut i = from;
    while i < end {
        match code[i] {
            b'(' => parens += 1,
            b')' => parens = parens.saturating_sub(1),
            b'[' => brackets += 1,
            b']' => brackets = brackets.saturating_sub(1),
            b'{' => braces += 1,
            b'}' => braces = braces.saturating_sub(1),
            b'=' if parens == 0 && brackets == 0 && braces == 0 && !for_loop => return false,
            b';' if parens == 0 && brackets == 0 && braces == 0 => return false,
            _ => {}
        }
        if is_ident_start(code[i]) {
            let wstart = i;
            let mut j = i + 1;
            while j < end && is_ident(code[j]) {
                j += 1;
            }
            let word = &code[wstart..j];
            if for_loop && word == b"in" && parens == 0 && brackets == 0 && braces == 0 {
                return false;
            }
            if word == needle {
                let mut k = j;
                while k < end && is_space(code[k]) {
                    k += 1;
                }
                // `name:` is a field name in a struct pattern, not a binder;
                // `field: name` binds, and `Foo::name` is a path.
                let field =
                    braces > 0 && code.get(k) == Some(&b':') && code.get(k + 1) != Some(&b':');
                let mut before = wstart;
                while before > 0 && is_space(code[before - 1]) {
                    before -= 1;
                }
                let prev = code.get(before.wrapping_sub(1));
                let path = matches!(prev, Some(b'.' | b'$'))
                    || (prev == Some(&b':') && code.get(before.wrapping_sub(2)) == Some(&b':'));
                if !field && !path {
                    return true;
                }
            }
            i = j;
            continue;
        }
        i += 1;
    }
    false
}

/// Whether the pattern `code` binds `name`: the identifier appears other than
/// as a field name (`name:`) or as a path segment (`Foo::name`, `$name`).
fn pattern_mentions_binding(code: &[u8], needle: &[u8]) -> bool {
    let mut i = 0;
    while i + needle.len() <= code.len() {
        if &code[i..i + needle.len()] == needle
            && (i == 0 || !is_ident(code[i - 1]))
            && (i + needle.len() == code.len() || !is_ident(code[i + needle.len()]))
        {
            let mut k = i + needle.len();
            while k < code.len() && is_space(code[k]) {
                k += 1;
            }
            let field = code.get(k) == Some(&b':') && code.get(k + 1) != Some(&b':');
            let mut before = i;
            while before > 0 && is_space(code[before - 1]) {
                before -= 1;
            }
            let prev = code.get(before.wrapping_sub(1));
            let path = matches!(prev, Some(b'.' | b'$'))
                || (prev == Some(&b':') && code.get(before.wrapping_sub(2)) == Some(&b':'));
            if !field && !path {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether a `match` arm's pattern in the body binds `name`.
fn arm_binds_name(code: &[u8], body: (usize, usize), needle: &[u8]) -> bool {
    let (start, end) = body;
    let mut i = start;
    while i + 2 <= end {
        if &code[i..i + 2] == b"=>" {
            let (mut parens, mut brackets, mut braces) = (0usize, 0usize, 0usize);
            let mut from = start;
            let mut j = i;
            while j > start {
                j -= 1;
                match code[j] {
                    b')' => parens += 1,
                    b'(' => {
                        if parens == 0 {
                            from = j + 1;
                            break;
                        }
                        parens -= 1;
                    }
                    b']' => brackets += 1,
                    b'[' => {
                        if brackets == 0 {
                            from = j + 1;
                            break;
                        }
                        brackets -= 1;
                    }
                    b'}' => braces += 1,
                    b'{' => {
                        if braces == 0 {
                            from = j + 1;
                            break;
                        }
                        braces -= 1;
                    }
                    b',' | b';' if parens == 0 && brackets == 0 && braces == 0 => {
                        from = j + 1;
                        break;
                    }
                    _ => {}
                }
            }
            if pattern_mentions_binding(&code[from..i], needle) {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether the function shadows `name` with a local: a parameter, a `let`,
/// `for` or match-arm binder, a closure parameter, or a nested function. A
/// bare `name` in the body then means that local, not the function.
fn rebinds_name(code: &[u8], params: (usize, usize), body: (usize, usize), name: &str) -> bool {
    let needle = name.as_bytes();
    if has_word(&code[params.0..params.1], needle) {
        return true;
    }
    if arm_binds_name(code, body, needle) {
        return true;
    }
    let (start, end) = body;
    let mut i = start;
    while i < end {
        if code[i] == b'|' && starts_closure(code, i) {
            let (mut parens, mut brackets, mut braces) = (0usize, 0usize, 0usize);
            let mut j = i + 1;
            while j < end {
                match code[j] {
                    b'(' => parens += 1,
                    b')' => parens = parens.saturating_sub(1),
                    b'[' => brackets += 1,
                    b']' => brackets = brackets.saturating_sub(1),
                    b'{' => braces += 1,
                    b'}' => braces = braces.saturating_sub(1),
                    b'|' if parens == 0 && brackets == 0 && braces == 0 => break,
                    _ => {}
                }
                j += 1;
            }
            if j < end {
                if j > i + 1 && pattern_mentions_binding(&code[i + 1..j], needle) {
                    return true;
                }
                i = j + 1;
                continue;
            }
        }
        if !is_ident_start(code[i]) {
            i += 1;
            continue;
        }
        let wstart = i;
        let mut j = i + 1;
        while j < end && is_ident(code[j]) {
            j += 1;
        }
        if &code[wstart..j] == b"let" {
            if pattern_binds(code, j, end, needle, false) {
                return true;
            }
        } else if &code[wstart..j] == b"for" {
            if pattern_binds(code, j, end, needle, true) {
                return true;
            }
        } else if &code[wstart..j] == b"fn" {
            let mut k = j;
            while k < end && is_space(code[k]) {
                k += 1;
            }
            if code[k..].starts_with(needle)
                && (k + needle.len() == code.len() || !is_ident(code[k + needle.len()]))
            {
                return true;
            }
        }
        i = j;
    }
    false
}

/// Whether the body passes the function itself as a value: a bare `name` or a
/// `Self::name` / `self::name` path in an argument or operand position. Calls
/// are `calls_itself`'s job. A local of the same name hides the bare form,
/// and field access, bindings, struct field names, paths into other items and
/// macro uses are not values.
fn passes_itself(code: &[u8], params: (usize, usize), body: (usize, usize), name: &str) -> bool {
    passes(code, params, body, name, true) || passes(code, params, body, name, false)
}

/// Whether `body` names the free function `name` as a value, or with `free`
/// false the function `name` of `Self`.
fn passes(
    code: &[u8],
    params: (usize, usize),
    body: (usize, usize),
    name: &str,
    free_names: bool,
) -> bool {
    let needle = name.as_bytes();
    let shadowed = rebinds_name(code, params, body, name);
    let (start, end) = body;
    let mut i = start;
    while i + needle.len() <= end {
        if &code[i..i + needle.len()] == needle
            && (i == 0 || !is_ident(code[i - 1]))
            && (i + needle.len() == code.len() || !is_ident(code[i + needle.len()]))
        {
            let path = preceded_by_self_path(code, i);
            let mut before = i;
            while before > 0 && is_space(code[before - 1]) {
                before -= 1;
            }
            let field = matches!(code.get(before.wrapping_sub(1)), Some(b'.' | b':'));
            let macro_var = matches!(code.get(before.wrapping_sub(1)), Some(b'$' | b'@'));
            let free = !path && !field && !macro_var && !shadowed && !preceded_by_fn(code, i);
            let mut j = i + needle.len();
            while j < end && is_space(code[j]) {
                j += 1;
            }
            // A call, macro use, field or binding name, path, or a match-arm
            // pattern is not the bare item.
            let not_value = matches!(code.get(j), Some(b'(' | b'!' | b':'))
                || (code.get(j) == Some(&b'=') && code.get(j + 1) != Some(&b'='))
                || code.get(j..j + 2) == Some(b"=>")
                || code.get(j..j + 2) == Some(b"::");
            let counts = if free_names { free } else { path };
            if counts && !not_value {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn has_guard(code: &[u8], text: &str, body: (usize, usize), start: usize) -> bool {
    let body_code = &code[body.0..body.1];
    if GUARDS
        .iter()
        .any(|g| find(body_code, g.as_bytes()).is_some())
    {
        return true;
    }
    let body_text = &text[body.0..body.1];
    if body_text
        .lines()
        .any(|line| line.trim_start().starts_with("// Depth:"))
    {
        return true;
    }
    let line_start = text[..start].rfind('\n').map_or(0, |n| n + 1);
    for line in text[..line_start].lines().rev() {
        let line = line.trim_start();
        if line.starts_with("#[") || line.starts_with("#![") || line.starts_with("//") {
            if line.starts_with("// Depth:") || line.starts_with("/// Depth:") {
                return true;
            }
        } else {
            break;
        }
    }
    false
}

fn source_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .expect("a source folder")
        .map(|entry| entry.expect("an entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            source_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if name != "tests.rs" && !name.ends_with("_tests.rs") {
                out.push(path);
            }
        }
    }
}

fn offenders(root: &Path, found: &mut BTreeSet<String>) {
    for krate in CRATES {
        let mut files = Vec::new();
        source_files(&root.join("crates").join(krate).join("src"), &mut files);
        for path in files {
            let text = std::fs::read_to_string(&path).expect("a source file");
            let code = strip_code(&text);
            let tests = test_ranges(&code);
            for f in functions(&code) {
                if tests
                    .iter()
                    .any(|&(start, end)| start <= f.start && f.start < end)
                {
                    continue;
                }
                if !(calls_itself(&code, f.body, &f.name)
                    || passes_itself(&code, f.params, f.body, &f.name))
                    || has_guard(&code, &text, f.body, f.start)
                {
                    continue;
                }
                let rel = path.strip_prefix(root).expect("under the root");
                found.insert(format!("{}:{}", rel.display(), f.name));
            }
        }
    }
}

/// The `impl` and `trait` blocks of `code`, each with the name of its type.
fn impls(code: &[u8]) -> Vec<(usize, usize, String)> {
    let mut out = Vec::new();
    let mut line = 0;
    while line < code.len() {
        let next =
            (code[line..].iter().position(|&b| b == b'\n')).map_or(code.len(), |n| line + n + 1);
        let text = String::from_utf8_lossy(&code[line..next]);
        let words = text.trim_start();
        let at = line + (text.len() - words.len());
        line = next;
        let words = words
            .strip_prefix("pub(crate) ")
            .or(words.strip_prefix("pub "))
            .unwrap_or(words);
        if !["impl ", "impl<", "trait ", "unsafe impl "]
            .iter()
            .any(|w| words.starts_with(w))
        {
            continue;
        }
        let Some(open) = body_open(code, at) else {
            continue;
        };
        let Some(close) = matching_brace(code, open) else {
            continue;
        };
        let header = String::from_utf8_lossy(&code[at..open]).into_owned();
        out.push((open, close, implemented(&header)));
    }
    out
}

/// The name of the type an `impl` or `trait` with this `header` is for:
/// `Walk` in `impl<'a> Visit for walk::Walk<'a>`.
fn implemented(header: &str) -> String {
    let of = match header.split_once(" for ") {
        Some((_, of)) => of,
        None => {
            // Past the parameters, `<'a, F: Fn(u8) -> u8>`.
            let mut depth = 0;
            let mut end = None;
            for (i, c) in header.char_indices() {
                match c {
                    '<' => depth += 1,
                    '>' if !header[..i].ends_with('-') => {
                        depth -= 1;
                        if depth == 0 {
                            end = Some(i + 1);
                            break;
                        }
                    }
                    c if c.is_whitespace() && depth == 0 => break,
                    _ => {}
                }
            }
            match end {
                Some(end) if header.starts_with("impl<") => &header[end..],
                _ => header
                    .split_once(char::is_whitespace)
                    .map_or("", |(_, of)| of),
            }
        }
    };
    let path = of.trim_start_matches(['&', ' ']);
    let path = path
        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
        .next();
    path.and_then(|p| p.rsplit("::").next())
        .unwrap_or("")
        .to_string()
}

/// The groups of functions of the source `text` that call each other in a
/// ring with no guard in it, by name; a function that only calls itself is
/// [`offenders`]' to find.
fn unguarded_rings(text: &str) -> Vec<BTreeSet<String>> {
    let code = strip_code(text);
    let tests = test_ranges(&code);
    let impls = impls(&code);
    let all = functions(&code);
    // The type whose `impl` a function is directly in.
    let owner = |f: &Function| {
        let within =
            |&&(open, close, _): &&(usize, usize, String)| open < f.start && f.start < close;
        let (open, _, of) = impls.iter().filter(within).max_by_key(|(open, ..)| *open)?;
        let nested =
            (all.iter()).any(|g| *open < g.start && g.body.0 < f.start && f.start < g.body.1);
        (!nested).then_some(of.as_str())
    };
    // The type `self` is of, inside a function in a method too.
    let around = |f: &Function| {
        (impls
            .iter()
            .filter(|(open, close, _)| *open < f.start && f.start < *close))
        .max_by_key(|(open, ..)| *open)
        .map(|(_, _, of)| of.as_str())
    };
    let open: Vec<&Function> = (all.iter())
        .filter(|f| {
            !tests
                .iter()
                .any(|&(start, end)| start <= f.start && f.start < end)
        })
        .filter(|f| !has_guard(&code, text, f.body, f.start))
        .collect();
    let mut named: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, f) in open.iter().enumerate() {
        named.entry(&f.name).or_default().push(i);
    }
    let called: Vec<Vec<usize>> = (open.iter())
        .map(|f| {
            let body = std::str::from_utf8(&code[f.body.0..f.body.1]).unwrap_or("");
            let words: BTreeSet<&str> = body
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .collect();
            let mut out = Vec::new();
            for word in words {
                let Some(those) = named.get(word) else {
                    continue;
                };
                let uses = |free| {
                    calls(&code, f.body, word, free) || passes(&code, f.params, f.body, word, free)
                };
                let (free, method) = (uses(true), uses(false));
                out.extend(those.iter().copied().filter(|&g| match owner(open[g]) {
                    None => free,
                    of => method && of == around(f),
                }));
            }
            out
        })
        .collect();
    let reached: Vec<BTreeSet<usize>> = (0..open.len())
        .map(|from| {
            let mut seen = BTreeSet::new();
            let mut work = called[from].clone();
            while let Some(f) = work.pop() {
                if seen.insert(f) {
                    work.extend(&called[f]);
                }
            }
            seen
        })
        .collect();
    let mut out = Vec::new();
    let mut done: BTreeSet<usize> = BTreeSet::new();
    for f in 0..open.len() {
        if done.contains(&f) || !reached[f].contains(&f) {
            continue;
        }
        let ring: Vec<usize> = reached[f]
            .iter()
            .copied()
            .filter(|&g| reached[g].contains(&f))
            .collect();
        done.extend(&ring);
        if ring.len() > 1 {
            out.push(ring.iter().map(|&g| open[g].name.clone()).collect());
        }
    }
    out
}

#[test]
fn functions_that_call_each_other_are_guarded_or_stated() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut new = Vec::new();
    let mut found: BTreeSet<(String, String)> = BTreeSet::new();
    let allowed: BTreeSet<(String, String)> = (GROUPED.iter())
        .flat_map(|(file, names)| {
            names
                .iter()
                .map(|name| (file.to_string(), name.to_string()))
        })
        .collect();
    for krate in CRATES {
        let mut files = Vec::new();
        source_files(&root.join("crates").join(krate).join("src"), &mut files);
        for path in files {
            let text = std::fs::read_to_string(&path).expect("a source file");
            let file = path
                .strip_prefix(&root)
                .expect("under the root")
                .display()
                .to_string();
            for ring in unguarded_rings(&text) {
                let ring: BTreeSet<_> = ring.into_iter().map(|name| (file.clone(), name)).collect();
                let names = |of: &mut dyn Iterator<Item = &(String, String)>| {
                    of.map(|(_, name)| name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                if !ring.is_subset(&allowed) {
                    new.push(format!(
                        "{file}: {} (all that call each other: {})",
                        names(&mut ring.difference(&allowed)),
                        names(&mut ring.iter())
                    ));
                }
                found.extend(ring);
            }
        }
    }
    let stale: Vec<String> = (allowed.difference(&found))
        .map(|(file, name)| format!("{file}: {name}"))
        .collect();
    assert!(
        new.is_empty() && stale.is_empty(),
        "functions that call each other without a guard or a `// Depth:` comment changed.\n\
         New (add a guard, a `// Depth:` reason, or an entry in GROUPED):\n{}\n\
         Stale (remove from GROUPED):\n{}",
        new.join("\n"),
        stale.join("\n")
    );
}

/// The rings of `text`, each as its names in order.
fn rings(text: &str) -> Vec<String> {
    let joined = |ring: BTreeSet<String>| ring.into_iter().collect::<Vec<_>>().join(" ");
    unguarded_rings(text).into_iter().map(joined).collect()
}

#[test]
fn functions_that_call_each_other_are_found() {
    let ring =
        "fn a(n: u8) { b(n) }\nfn b(n: u8) { c(n) }\nfn c(n: u8) { a(n) }\nfn d(n: u8) { a(n) }\n";
    assert_eq!(rings(ring), ["a b c"]);
    let passed = "fn a(v: Vec<u8>) { v.map(b) }\nfn b(n: u8) { a(vec![n]) }\n";
    assert_eq!(rings(passed), ["a b"]);
    let alone = "fn a(n: u8) { a(n) }\nfn b(n: u8) { a(n) }\n";
    assert_eq!(rings(alone), [""; 0]);
}

#[test]
fn a_guard_in_every_ring_is_enough() {
    let guarded = "fn a(n: u8) { budget.nesting(PASS)?; b(n) }\nfn b(n: u8) { a(n) }\n";
    assert_eq!(rings(guarded), [""; 0]);
    let stated = "/// Depth: one frame for each arm.\nfn a(n: u8) { b(n) }\nfn b(n: u8) { a(n) }\n";
    assert_eq!(rings(stated), [""; 0]);
    let past_the_guard =
        "fn a(n: u8) { self.deeper()?; b(n) }\nfn b(n: u8) { a(n); c(n) }\nfn c(n: u8) { b(n) }\n";
    assert_eq!(rings(past_the_guard), ["b c"]);
}

/// A method and a function of one name, or two types' methods, aren't one.
#[test]
fn a_call_goes_to_its_own_type_s_function() {
    let own =
        "impl<'a> Walk<'a> {\n    fn a(&self) { self.b() }\n    fn b(&self) { Self::a(self) }\n}\n";
    assert_eq!(rings(own), ["a b"]);
    let others = "impl One {\n    fn a(&self) { self.b() }\n}\nimpl Drop for two::Two<'_> {\n    \
                  fn b(&self) { self.a() }\n}\n";
    assert_eq!(rings(others), [""; 0]);
    let free = "impl One {\n    fn a(&self) { b(self) }\n    fn b(&self) { self.a() }\n}\nfn b(x: &One) {}\n";
    assert_eq!(rings(free), [""; 0]);
}

#[test]
fn self_recursion_is_guarded_or_stated() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut found = BTreeSet::new();
    offenders(&root, &mut found);
    let allowed: BTreeSet<String> = ALLOWED.iter().map(|s| s.to_string()).collect();
    let new: Vec<&String> = found.difference(&allowed).collect();
    let stale: Vec<&String> = allowed.difference(&found).collect();
    assert!(
        new.is_empty() && stale.is_empty(),
        "self-recursion without a guard or a `// Depth:` comment changed.\n\
         New (add a guard, a `// Depth:` reason, or an allowlist entry):\n{}\n\
         Stale (remove from ALLOWED):\n{}",
        new.iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("\n"),
        stale
            .iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    );
}

/// A name in a string or a line comment is not a call.
#[test]
fn strings_and_comments_do_not_count() {
    let text = r#"
fn probe(n: usize) -> usize {
    let _ = "probe(n)";
    // probe(n)
    n
}
"#;
    let code = strip_code(text);
    let f = functions(&code)
        .into_iter()
        .find(|f| f.name == "probe")
        .expect("probe");
    assert!(!calls_itself(&code, f.body, &f.name));
}

/// A method call on another receiver is not self-recursion; `self.` and
/// `Self::` are.
#[test]
fn only_free_or_self_calls_count() {
    let text = r#"
fn free(n: usize) -> usize {
    free(n - 1)
}
impl T {
    fn only_other(&self, other: &T) {
        other.only_other();
    }
    fn self_call(&self) {
        self.self_call();
    }
    fn path_call(&self) {
        Self::path_call();
    }
}
"#;
    let code = strip_code(text);
    let found = functions(&code);
    let calls = |name: &str| {
        let f = found.iter().find(|f| f.name == name).expect("a function");
        calls_itself(&code, f.body, &f.name)
    };
    assert!(!calls("only_other"));
    assert!(calls("self_call"));
    assert!(calls("path_call"));
    assert!(calls("free"));
}

/// Whether the named function in `text` passes itself as a value.
fn passes_by_name(text: &str, name: &str) -> bool {
    let code = strip_code(text);
    let f = functions(&code)
        .into_iter()
        .find(|f| f.name == name)
        .expect("the function");
    passes_itself(&code, f.params, f.body, &f.name)
}

/// The function passed by name, in each form, is self-recursion.
#[test]
fn a_name_passed_as_a_value_is_self_reference() {
    let text = r#"
fn mapped(v: Vec<usize>) -> Vec<usize> {
    v.into_iter().map(mapped).collect()
}
fn chained(v: Option<usize>) -> Option<usize> {
    v.and_then(chained)
}
fn by_path(v: Option<usize>) -> Option<usize> {
    v.map(Self::by_path)
}
fn by_self_path(v: Option<usize>) -> Option<usize> {
    v.map(self::by_self_path)
}
fn borrowed(v: usize) -> &'static str {
    &borrowed
}
"#;
    assert!(passes_by_name(text, "mapped"));
    assert!(passes_by_name(text, "chained"));
    assert!(passes_by_name(text, "by_path"));
    assert!(passes_by_name(text, "by_self_path"));
    assert!(passes_by_name(text, "borrowed"));
}

/// A field access, a local that hides the name, and a struct field name are
/// not the function passed as a value.
#[test]
fn field_access_and_locals_are_not_self_reference() {
    let field = "struct S { probe: usize }\nfn probe(s: &S) -> usize { s.probe }\n";
    assert!(!passes_by_name(field, "probe"));

    let local = "fn probe() -> usize { let probe = 3; probe }\n";
    assert!(!passes_by_name(local, "probe"));

    let struct_field = "struct S { probe: usize }\nfn probe() -> S { S { probe: 1 } }\n";
    assert!(!passes_by_name(struct_field, "probe"));
}
