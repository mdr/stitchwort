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

Counted with a compiler that logs each second try with who asked for it (27 December, batch 94 with SW-8866):

| | failed | passed | asked for only by a search or a hint |
|---|---|---|---|
| fmt | 42 | 1 (`readsAtFraction`) | 0 |
| Accepted examples, all 1,423 | 0 | 1 (`lambda-held-for-a-later-lambda`) | 0 |
| AoC, roguelike, std, trials 13 and 14 | 0 | 0 | 0 |

No search or hint set the flag where the program hadn't, `note_moved_lambda` included. With the search from before SW-8866 the flag did
leak, five times, all in `followsFieldsAt`, and all five second tries failed. The log goes off on those five, and on a program of 19
lines whose second try only a search asks for.

## The steps of a search

`sibling_law` reads back what is to be proved before it tries a law. That read-back was left out of `known_arms::steps` but not made
`Budget::aside`, so its steps came off the `cases` around it, up to about 9,000 for each of 80 searches in
`examples/reject/sql-only-reads-writes.sw`. With them the example reports a worse error (`E-CASES` at 25:44 for `E-CASES-BUDGET` at
25:11, whose note names the part that nothing proves). It is `aside` now. Everything else in that search is inside `aside` or reads only
terms already made (`one_argument`, `shape`, `ruled_out` with `body_seen`, `far_from`), which takes no steps.

Runs of the example on the state that showed it (4cfd958903 with its own std, no trace), where only the read-back differs:

| Read-back | Error | Runs |
|---|---|---|
| charged | `E-CASES`, the worse one | 2 |
| in `aside` | `E-CASES-BUDGET` | 2 |
| charged, with no opened call's value kept | `E-CASES-BUDGET` | 2 |
| in `aside`, with none kept | `E-CASES-BUDGET` | 1 |
| left out (no search here gets as far as a law, so the answer is the same) | `E-CASES-BUDGET` | 1 |

So `aside` is enough here, but steps are not all of it: the worse error needs the steps charged and the values kept. A call that is opened keeps its value (`Unfolding::kept` in `core/src/value.rs`), and what comes next reads
it at no cost. `aside` leaves such values kept, so a search can still change a little of what is around it.

The example is that close to a limit. No single `cases` comes near its own 20,000,000 steps (the longest takes 11,977,579). What runs
out is the 40,000,000 that all tries going past sealed calls share: traced, and with no search, 70 of them take 38,763,762 and the 71st
is cut short. How many steps that one lacks wasn't measured. With batch 94 the better error comes back even with the read-backs charged,
so there the example says nothing of this mend, and the unit test in `sibling_law.rs` does. Which failure is reported is SW-8888.

`STITCHWORT_TRACE_CASES` changes the outcome here as well (SW-8889): with it on for `renameReads` the compiler of SW-8866 gave the better
error, in two runs, and without it, or with it on for a name that isn't there, the worse one, in every run. The trace's text is made in
`Budget::unseen`, which gives back its steps. Values it leaves kept would explain that; this wasn't tested.

## Every field

**Taken back by `LeftForRetries`:** `settled`, `let_rows`, `holes_retry_skipped`, `variable_plans`, `proposition_waited`,
`equation_wanted`, `outer_rows`, `moved_open` as before.
Added now:

| Field | What a search did with it |
|---|---|
| `lambda_waits` | gave the application around it a second try (above) |
| `holes_rescued` | made a retry of the holes around it look useful, and it was made again |
| `rewrite_places.tries`, `.said` | took from the second tries that the `rewrite`s around it share |
| `hole_log` | listed `_`s whose unknowns are gone |
| `unfold_path`'s count of results kept (a thread's, not in `Decl`) | made a failure around it look as if the step had mattered |
| `row_joins` (SW-8890) | put its own clash in place of the program's, so that a list, an `if` or a record whose functions a wider type joins was refused |

Does taking these back refuse a program that a search had helped? In the corpora counted above, no: of all the fields here, a search or
hint changed only `known_arms.taken` (1,196 times) and `row_joins` (7). And by reading, for each:

- `lambda_waits`: no, as above.
- `holes_rescued`: no. The retry is left out only where it would be the same again from the same state. It differs only through a retry
  accepted inside it, and here only the search had one.
- `row_joins`: not ruled out. It counts only where the whole body has failed and is checked once more with wider types
  (`Elaborator::rows_joined`), and a search's own clash could be what asked for a second check that passes. Of the seven shapes tried
  none was accepted for one, and it would be by chance: the clash is of code that the program doesn't have.
- `unfold_path`'s count: no. It asks for a try with that step off. If the program kept none of the step's results, that try does what
  the first did.
- `rewrite_places`: no. It gives second tries back, so only more is tried.
- `hole_log`: no. The unknowns that the search logged were undone with it, so they are no premises of the rule.

**Taken back by `known_arms::uncounted`,** which the searches run in, but for `left_out.rs`: the notes of `further` (`noted`, `found`,
`clearer`, `failing`, `tries`, `ran_out`, `unjudged`), and the search's steps in `known_arms.noted`.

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
| `further.hint_steps` | counts what the searches for hints took, for a limit on them all; only what a message or a warning says hangs on it |
| `leaf_log`, `arm_reach` | of what arms were reached, which every attempt undone adds to as well; `leaf_log`'s place in the tree is put back |

**Only a message or a warning reads them,** never whether something checks. An attempt undone leaves them in the same way:
`arguments_at`, `bool_result_hints`, `auto_equation_failed`, `if_retry_failed`, `row_joins.clash`'s `told`, `text_fallbacks`,
`text_fixed_vars`, `text_fixed_uses`, `matches_shown`, `kept_by_a_check`, `case_lines`, `failed_instance` (a derive's note of what
to wait for), `said_where.noted`, `builds.allowed` (from the error reported).

`failed_mentioned` and `stuck_on_goal` stay on purpose where the search may have printed what the error goes on to say. `sibling_law`
puts them back itself.

**Not taken back, and not settled.** Taking these back could refuse a program that is accepted today only thanks to a search, and that
is a narrowing, however unlikely. Nobody has seen one.

| Field | What is open |
|---|---|
| `laws_kept`, `unfound` | Both go by where a `match` is written, and a search checks the program's own arguments, at the same places. So a search can note a `match` that, checked by the program against another goal, wasn't noted, and the program's is then made with the laws taken out first, or as nested ones. That is another way, and it could prove what the first didn't. SW-8893 |
| `cases_followed.ran_out` | The same for a `cases`: where the body fails for good because one ran out, the program's at the place noted follows the program in the last check (`cases_followed.rs`). SW-8893 |
| `known_arms.saved`, and all that `left_out.rs` counts and notes, as it isn't in `uncounted` | What the second check of a body may take grows with the steps counted (`further::Checks::allowed`), and a note sets that check off. SW-8893 |
| `further.another_type` | It has the error of an argument marked as one that no other way avoids (`unavoidable.rs`), so that the other ways are skipped. A search overwrites it. Where that hides the program's own mark, ways are tried that taking it back would skip. They can't succeed if the mark is right, and nothing more than that is known. SW-8893 |
| what `note_composition` leaves | It runs where a declaration checks, and has only a `Snapshot`. With `LeftForRetries` the older fields would be taken back there for the first time, and most of them ask for another way of checking. SW-8893 |
| `known_arms.whole`, `.resting` | The 40,000,000 steps shared by the later tries of `cases`. A `cases` that fails in a search takes from them, so one of the program's may have fewer and be refused. Giving them back can only let more be tried. In the corpora above no search took any |

## Who elaborates only to word something

| Where | What it takes back |
|---|---|
| `check/sibling_law.rs`, `matching/near.rs`, `check/written_argument.rs` | `Snapshot` and `LeftForRetries`, in `uncounted` |
| `left_out.rs` | `Snapshot` and `LeftForRetries`, not in `uncounted` |
| `said_where.rs` (SW-8872) | The whole check, with `set_aside`, `forget_check` and `put_back`: it runs once the body has failed for good, and its result is never used. What stays in `Decl` nobody reads any more but messages. Its own list is taken when it begins, and nothing is noted while it looks |
| `lint.rs` `note_moved_lambda` | `Snapshot`, and now `LeftForRetries`: the declaration goes on after it |
| `lint.rs` `note_composition` (two places) | `Snapshot` only (SW-8893). It left nothing but steps too |
| `pipe.rs` `unrefined_note`, `lib.rs` `note_arm_type`, `lint_fact_hints.rs`, `lint_if_name.rs` | `Snapshot`, and since SW-9207 `row_joins` (`undo::only_to_say`). In the corpora they left nothing but steps (SW-8891, below) |
| `no_effect.rs` | `Snapshot`, and `LeftForRetries` by `for_a_hint` |
| `check/apply.rs` `function_ability_help`, `sibling_note`; `rewrite.rs` `at_argument_note`; `named.rs` `rigid_notes`; `field_value.rs` `makers_of`, `waits_of`; `check/checking.rs` `parts_make_record`; `check/infer.rs` `codomain_is_value`; `dot.rs` `members_after` | `Snapshot`, and since SW-9207 `row_joins` (`undo::only_to_say`). All are at an error. Of the rest, each can leave what the four searches could. Not counted, so not changed |
| `field_value.rs` `wrapped_field_note`, `read_for_instance`; `rewrite.rs` `checks_without_rewrite`, `other_direction_rewrites`; `check/checking.rs` `rfl_against_other`; `effects.rs` `list_traverse_as_map`; `omega/mod.rs` `note_redundant_items`; `left_out.rs`, around its trials; `check/made_up.rs` | The same (SW-9207) |
| `interfaces.rs` `findable`, `lib.rs` `fills_in` and `deletable` | `Snapshot`, and no lambda of the program is elaborated in them |

The other trials undone in full (`new_types::range_type`, `membership`, `effects::computed_call_reaches`, `if_line`) decide how the
program is read. They are part of its check, not of a message.

## The steps of a hint

A hint made while a declaration checks takes steps too. The most that one took: `note_arm_type` 2,926, `no_effect.rs` 2,597, `left_out.rs`
1,672, `note_composition` 1,144, `note_moved_lambda` 407. The first runs in `aside`, and `left_out.rs` with limits of its
own. The others come off the attempt around them, and shouldn't. `aside` alone won't do: `note_composition` and `note_moved_lambda` pass a fatal error on, and
running out of a limit of their own is one, so a program would be refused for a hint. They need "ran out means no hint"
with it, and a test.
