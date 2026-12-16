# SW-4627: per-program session state across the language server's rewinds

Audit by reading (16 Dec 2026, after SW-4632). The question: which state an
elaboration appends to survives `Session::rewind` (the mark/rewind in
`crates/driver/src/live.rs`: `rewind_to`, `rebase`, the step's cancelled and
waiting paths, `complete_library`), and can a stale entry reach what a later
check reports?

`Elaborator::rewind` and `state::Session::rewind` name every field, so each
field below is a deliberate choice; the table says whether the choice is safe
for the language server.

## `state::Session` (`crates/elab/src/state/session.rs`)

| Field | After a rewind | Reaches output? |
|---|---|---|
| `broken_tests`, `failed_decls` | Survive `Session::rewind`. `Session::load` and `prepare_analysis` clear them (SW-4632). `LiveProject::rewind_to` and `rebase` retain the namespaces still kept. | **Yes, until this ticket**: `failed_decls` feeds `failed_signature_notes` (a note in `E-INSTANCE-NONE`), `reliance.rs` and `audit.rs` statuses; `broken_tests` feeds `test_span` and the hosts' test results. A step cancelled part way, or sent back to wait for the rest of the library, rewound without dropping what its half-made check logged, and `rewind_to` doesn't run on every path (a cancel that doesn't end in an edit; the waiting path). Fixed below. |
| `failed_sources` | Survives; entries are replaced per namespace (`note_failed_sources` retains out the namespace's own keys first). | No: read only for a key the scope says failed, and a namespace's failed keys are rewritten whenever it is checked. A rewound namespace's keys are no longer in scope. |
| `waiting_names` | Survives; `fail_unchecked_names` inserts or removes every key of the module. | No: `waiting_without_definition` also requires the scope to hold the key as `Failed`. |
| `blocked` | Survives (keyed by `DefId`, which a rewind reuses). | No: read only where `tables.is_unfinished(Def(id))`, whose row is written together with `blocked`. Relies on that pairing; nothing tests it. |
| `derive_waiting` | Copied into the mark, put back. | No. |
| `expansions`, `walks`, `facts` | Survive; recorded for the caller. | Not in the language server. `expand_action` (lsp) calls `record_expansions` first, which empties the list, then `take_expansions`. `walks`/`facts` are read only by `check --expand-walk`/`--expand-facts`. One cost: a pooled session that served an expansion keeps recording expansions for later checks (memory growth, no output). |
| `stats`, `cache_stats`, `instance_waits`, `type_index_tally`, `standalone_inputs` | Survive; counters. | Counters only. The live code compares `cache_stats.held` before and after a step, so cumulative values are fine. |
| `include_files`, `include_locations`, `namespace_sources`, `namespace_keys`, `failed_namespaces`, `replayed_names`, `library_reach`, `equation_reach`, `project`, `owners`, `paths`, `library` | Put back (marks or `Logged` journal). | No. |
| `assumed`, `core_link_names`, `library_interface_digest`, `core_digest`, `journal`, `interface_entry` | Not rewound by design (floors, set around loads, computed once, taken at once). | No. |

## Other `Elaborator` fields

| Field | After a rewind | Reaches output? |
|---|---|---|
| `kernel`, `tables`, `scope`, `unit`, `caches`, `attempt`, `decl` | Cut or put back; `crates/driver/tests/projects/rewind.rs` compares against a fresh session. | No. |
| `goals` | Replaced with an empty value. | No (lost, not stale: goal views for namespaces kept come from the answers made when they were checked). |
| `present.goal_snapshots` | Cleared (all of them, kept namespaces' too). | Not stale; `search --at` after a rewind finds no goals of kept namespaces until they are checked again. Not changed here. |
| `present.nav` | Rewound by the journal. | No. |
| `present.counterexample_log`, `counterexample_memo` | Survive: the log is for tests (only filled when `log_counterexamples` is on), the memo is keyed by the statement's content. | No, provided `MemoKey` holds everything the search read; not audited here. |
| `library_warnings` | Cut. | No. |
| `options` | Settings, kept. | No. |

## The bug and its fix

`LiveProject::step` marks the session, checks the next namespace, and on a
cancellation or a "waiting for the rest of the library" result rewinds to the
mark. `Session::rewind` doesn't touch the two logs, so what the half-made
check logged stayed: entries for declarations that failed only because the
check stopped (`k`, a test that "uses bad" while `bad` wasn't yet checked),
or, in a later namespace, entries that the finished check wouldn't log at
all. Nothing dropped them: `rewind_to` drops the entries of namespaces not
kept, but only an edit that rewinds steps runs it; a cancel that doesn't end
in such an edit, and the waiting path, never reached it.

Test (fails before the fix, `a_cancelled_check_leaves_the_failed_logs_a_fresh_checks`
in `crates/driver/tests/projects/rewind.rs`): cancel a live check at each of
the first eight cache lookups, finish, and compare the logs with a fresh
run's. Before: lookup 1 gave `[Log.A.k, Log.A.test "uses bad", Log.A.bad, Log.A.test "own"]`
against the fresh `[Log.A.bad, Log.A.test "own"]`; lookup 2 added
`Log.B.useBad` and `Log.B.b`. After: all eight equal the fresh logs.
`an_edit_that_fixes_a_namespace_empties_its_failed_logs` (edit, fix, break,
fix, break) passed before and after: the edit path is right.

Fix: the two rewinds in `step` (cancelled, waiting) drop the logs of the
namespace being checked (`retain_broken_tests(|ns| ns != name)`), the same
call `rewind_to` and `rebase` use.

## Not covered

- The waiting path's fix has no test of its own (it needs a partial library
  session whose check holds on a library file and logs a failure first; the
  same one-line change as the cancelled path).
- `blocked`'s pairing with `tables.is_unfinished` is by construction only.
- `goal_snapshots` being cleared for kept namespaces is a loss of
  `search --at` answers after an edit, not stale content; filed as a
  question, not changed.
