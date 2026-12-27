# What a search for a message leaves behind (SW-8881)

A search made only to word an error elaborates code again and undoes it. `undo::Snapshot` takes back the attempt's state, and
`undo::LeftForRetries` what a failure leaves in `Decl` for the code around it. This lists every field of `Decl`, so that the next one is
decided on purpose.

## The one that started it

`Decl::lambda_waits` says whether a lambda in the application being checked was put off. If the application then fails, it is
elaborated once more with every lambda held (`waiting_for_the_outermost`). A law tried for a message may put off a lambda of its own,
and the flag stayed set for the application around the search: a second try for nothing. fmt's `followsFieldsAt` had five.

Can such a second try succeed, so that a program is accepted only thanks to a search? By reading, no. The flag is read in three places:
where a lambda has failed inside another tried in place, where an arm known to fail repeats that, and in the comparison of two arms'
rules. If the program put no lambda off, none of the first two happened in it, so `Never` in place of `Allowed` changes no step of the
try, and it fails as the first did. The count is below.

Counted with a compiler that logs each second try with who asked for it (27 December, batch 94): fmt, AoC, the roguelike, std, 1,423
accepted examples and trial 14. There were 44 second tries, 42 failed and 2 passed, and the program had asked for every one:
fmt's `readsAtFraction` and `examples/accept/lambda-held-for-a-later-lambda.sw`. No search or hint set the flag where the program
hadn't, `note_moved_lambda` included. TRIAL13The log goes off: on a program of 19 lines whose second try only a search asks for, and on the
five in `followsFieldsAt` with the order of laws from before SW-8866.

## The steps of a search

`sibling_law` reads back what is to be proved before it tries a law. That read-back was left out of `known_arms::steps` but not made
`Budget::aside`, so its steps came off the `cases` around it, up to about 9,000 for each of 80 searches in
`examples/reject/sql-only-reads-writes.sw`. That moved where a `cases` ran out, and the error reported with it. Everything else in that
search is inside `aside` or reads only terms already made (`one_argument`, `shape`, `ruled_out` with `body_seen`, `far_from`), which
takes no steps.

The margin there is small. No single `cases` comes near its own 20,000,000 steps (the longest takes 11,977,579). What runs out is the
40,000,000 that all tries going past sealed calls share: with no search, 70 of them take 38,763,762 as the trace counts them, and the
71st is cut short. The read-backs added 85,362 to that sum, 0.2 % of what is shared, and it was enough. With batch 94's std,
the same read-backs still charged, the old error came back by itself. So which error
this example reports can change with any small change to std or the elaborator. That isn't mended here. How many steps the 71st try
lacks wasn't measured.

`STITCHWORT_TRACE_CASES` changes the outcome here as well: with it on for `renameReads` the compiler of SW-8866 gave the old error, twice
in two runs, and without it, or with it on for a name that isn't there, the new one, in every run. So making the trace's text
(`case_path::shown`, in `Budget::unseen`, which gives back its steps) leaves something behind that isn't a step. What, wasn't found. A
search's text may do the same: `aside` keeps its steps off the attempt, and no more.

## Every field

**Taken back by `LeftForRetries`:** `settled`, `let_rows`, `holes_retry_skipped`, `variable_plans`, `proposition_waited`,
`equation_wanted`, `outer_rows`, `moved_open` as before.
Added now:

| Field | What a search did with it |
|---|---|
| `lambda_waits` | gave the application around it a second try (above) |
| `holes_rescued` | made a retry of the holes around it look useful, and it was made again |
| `cases_followed.ran_out` | had a `cases` of the search followed when the body is checked again |
| `laws_kept`, `unfound` | had one more way tried around it |
| `rewrite_places.tries`, `.said` | took from the second tries that the `rewrite`s around it share |
| `hole_log` | listed `_`s whose unknowns are gone |
| `unfold_path`'s count of results kept (a thread's, not in `Decl`) | made a failure around it look as if the step had mattered |

**Taken back by `known_arms::uncounted`,** which every search runs in, `left_out.rs` too now: the notes of `further` (`noted`, `found`,
`clearer`, `failing`, `tries`, `ran_out`, `unjudged`, and now `another_type`), and `known_arms.taken` and now `.saved`, which are what
`known_arms::steps` counts.

**Taken back by `Snapshot`:** `step_lines`, `builds.made`, `preadmitted.deferred`.

**Set and put back around what they are for,** so that a search leaves them as they were: `no_propagation`, `no_hole_propagation`,
`no_variable_propagation`, `no_argument_propagation`, `no_holding`, `holes_by_arguments`, `holes_watched`, `holes_retry`,
`holds_put_off`, `checked_again`, `in_place_trial`, `proof_depth`, `bare_rows_pure`, `unjudged_pure`, `late_literals`, `condition`,
`not_coerced`, `in_hint_trial`, `unlisted`, `in_arm_probe`, `in_left_out_trial`, `call_checked`, `conjunction`, `app_expected`,
`written_expected`, `made_up_types`, `failed_arms` (each walk of a `match` has its own), `guard_refined`, `unrefined_guards`,
`guard_no_retry`, `plain_bool_ifs`, `errors_only`, `coverage_only`, `only_tested`, `taken_proofs`, `laws_first`, `search_rows`,
`further.unjudged_counted`, `performs_memo.bypass` and `.head`.

**Set by the declaration, not by the check of an expression,** which has no way to change them: `sides_capture`, `header_literals`,
`bool_statement`, `variable_propagation`, `settle_propositions`, `settling`, `settle_off`, `decreasing`, `recursion`, `arounds`,
`read_backs`, `pending_run_bodies`, `run_twins`, `run_seeds`, `owner`, `body_type`, `signature_matches`, `owner_unfolding`,
`owner_helpers`, `local_helpers`, `total_rows_only`, `row_seeds`, `in_instance_signature`, `generating_unsealed`, `arm_probe`,
`local_asts`, `guard_nodes`, `case_lines` beyond a search's own, `preadmitted` but for `deferred`, `cases_followed.again`,
`said_where.looking` and `.wanted`.

**Facts, the same whoever finds them:**

| Field | Why it may stay |
|---|---|
| `failed_cases` | each is kept with its whole question, and only if its steps weren't cut short. A search whose own steps run out stops with a certain error, which isn't kept |
| `known_arms.failed` | the same, and with the rules it was checked by: `only_tested`, on in three of the four searches, is one of them, and `in_left_out_trial` in the fourth |
| `wanted_equation`, `auto_equation` | by the `match`, its goal and hypotheses, as from any attempt undone; not written where the retry ran out |
| `performs_memo` | an answer lasts only while the expression it is of is borrowed, so not after a search's own expressions |
| `context_mentions` | compared with its type and the solutions of its unknowns before it is used |
| `builds.reads`, `builds.wanted` | where the source has a `.read`; the type is set again each time one is checked |
| `type_names`, `ne_ascii`, `keep_arms`, `char_patterns`, `byte_patterns`, `text_spans`, `repeat_arms`, `computed_matches` | of the source, by where it is written |
| `further.receivers` | numbers them; only which came later counts |
| `leaf_log`, `arm_reach` | of what arms were reached, which every attempt undone adds to as well; `leaf_log`'s place in the tree is put back |

**Only a message or a warning reads them,** never whether something checks. An attempt undone leaves them in the same way:
`arguments_at`, `bool_result_hints`, `auto_equation_failed`, `if_retry_failed`, `row_joins.clash`'s `told`, `text_fallbacks`,
`text_fixed_vars`, `text_fixed_uses`, `matches_shown`, `kept_by_a_check`, `case_lines`, `failed_instance` (a derive's note of what
to wait for), `said_where.noted`, `builds.allowed` (from the error reported).

`failed_mentioned` and `stuck_on_goal` stay on purpose where the search may have printed what the error goes on to say. `sibling_law`
puts them back itself.

**Not taken back, and not settled:**

| Field | What is open |
|---|---|
| `known_arms.whole`, `.resting` | the 40,000,000 steps shared by the later tries of `cases`. A `cases` that fails in a search takes from them, so one of the program's may have fewer and be refused. Giving them back can only let more be tried. In fmt, AoC, the roguelike and std no search took any |
| `row_joins` | the clash that an open literal reads. It counts only where the whole body has failed and is checked once more with wider types (`Elaborator::rows_joined`), so a body that checks the first time is the same either way. Otherwise a search can overwrite the program's clash, and a join is lost; or its own clash can be what asks for a second check that passes, and taking it back would refuse that program. Seven searches in four declarations of fmt left another clash |

## Who elaborates only to word something

| Where | What it takes back |
|---|---|
| `check/sibling_law.rs`, `matching/near.rs`, `check/written_argument.rs`, `left_out.rs` | `Snapshot` and `LeftForRetries`, in `uncounted` |
| `said_where.rs` (SW-8872) | The whole check, with `set_aside`, `forget_check` and `put_back`: it runs once the body has failed for good, and its result is never used. What stays in `Decl` nobody reads any more but messages. Its own list is taken when it begins, and nothing is noted while it looks |
| `lint.rs` `note_moved_lambda`, `note_composition` (two places) | `Snapshot`, and now `LeftForRetries`: the declaration goes on after them |
| `pipe.rs` `unrefined_note`, `lib.rs` `note_arm_type`, `no_effect.rs`, `lint_fact_hints.rs`, `lint_if_name.rs` | `Snapshot` only. In the corpora they left nothing but steps (below) |
| `check/apply.rs` `function_ability_help`, `sibling_note`; `rewrite.rs` `at_argument_note`; `named.rs` `rigid_notes`; `field_value.rs` `makers_of`, `waits_of`; `check/checking.rs` `parts_make_record`; `check/infer.rs` `codomain_is_value`; `dot.rs` `members_after` | `Snapshot` only. All are at an error. Each can leave what the four searches could. Not counted, so not changed |
| `check/made_up.rs`, `interfaces.rs` `findable`, `lib.rs` `fills_in` and `deletable` | `Snapshot`, and no lambda of the program is elaborated in them |

The other trials undone in full (`new_types::range_type`, `membership`, `effects::computed_call_reaches`, `if_line`) decide how the
program is read. They are part of its check, not of a message.

## The steps of a hint

A hint made while a declaration checks takes steps too. The most that one took: `note_arm_type` 2,926, `no_effect.rs` 2,597, `left_out.rs`
1,672, `note_composition` 1,144, `note_moved_lambda` 407. The first runs in `aside`, and `left_out.rs` in `uncounted` now. The others come
off the attempt around them, and shouldn't. `aside` alone won't do: `note_composition` and `note_moved_lambda` pass a fatal error on, and
running out of a limit of their own is one, so a program would be refused for a hint. They need "ran out means no hint"
with it, and a test.
