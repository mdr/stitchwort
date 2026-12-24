# Audit of the night of 23 December 2026 (SW-7935, SW-7911)

What changed in the kernel, the elaborator and generated code between
23 Dec 2026 18:00 (`d8ed1f92f6`) and main at `068ee04c27`, read and probed for
unsoundness, for narrowing, and for statements shown otherwise than checked.
Probes ran on batch 28's compiler (main at `068ee04c27`); comparisons used
batch 3's (main at about `11678c08f2`, 23 Dec 21:10) with that commit's
library. The probe files are in
[night-of-23-dec-audit/](night-of-23-dec-audit/).

## Verdict

**Nothing unsound was found, and no new narrowing.** Every false statement
tried was refused, and for the right reason. The kernel's own change that
night is small and adds nothing it trusts. What was found is display: four
untidy messages and one that prints two different terms alike.

The audit was about an hour of reading and probing, with some sixty false or
hostile statements tried. The parts not covered are listed at the end; the
largest is the runtime's handler code, where a mistake would not make a false
theorem pass but would make a program do something other than what was
proved of it.

## Findings

None is unsound and none is a wrong refusal.

### Misleading display

1. **Two different handlers on one computation print the same.**
   `(handle c () with …)` hides the clauses, so the note "computing both
   sides gives `(handle c () with …)` and `(handle c () with …)`" shows two
   sides that look equal and aren't (`h1.sw.txt`, `t1`: `Clock.fixed 1 c =
   Clock.fixed 2 c`). There the next note says where they differ ("`resume
   1` against `resume 2`"), so the reader isn't left stranded. Where only one
   side is shown (`t4`'s second arm: "computing the left side gives `(handle
   c () with …)`"), nothing says which handler it is. From SW-7784. A fix
   would name the handler's function where the fold came from one
   (`(Clock.fixed 2 handling c ())`), or print the clauses when two sides
   print alike.

### Untidy

2. **A proof field is printed in full after the step into an `if h:`
   branch** (SW-7887). The goal after `rewrite ok`, and `cases`' "goal:"
   note, show `ok = { holds = True, sound = e => e transported along
   (byComputing transported along …), complete = … }.sound byComputing`
   where the counterexample in the same message shows `ok = …`
   (`f1.sw.txt`, `f2` and `f3`; recorded in the new snapshot
   `soundness/rewrite-if-branch-not-taken`, which moves when this is fixed).
3. **Advice names a hypothesis the reader can't write.** `cases`' note on
   `f1.sw.txt`, `f2` says "`rewrite %case1 then …` does", with `%case1` the
   split's own hypothesis; `ok`, in scope and of the same proposition, is
   the name to offer.
4. **A function passed by name is shown eta-expanded**: `Clock.fixed 1 c` is
   printed `Clock.fixed 1 (x => c x)` in goals and mismatches (`h1.sw.txt`,
   every theorem).
5. **`Json.Number.plain` of `0e5` is `000000`**, used only in error
   messages; what is written back as JSON is right (`0e5`; `k1.sw.txt`).
   `-0e2` is written back `0e2`: the sign of a negative zero is dropped,
   which matters only to a reader that reads JSON numbers as floats.
6. **A costly hypothesis nothing needs fails `byFacts`** with
   `E-CASES-BUDGET` (`n1.sw.txt`, `a3`: `h: slow 22 = x`). The same on
   batch 3, so not from this night.

## What was looked at and not found wanting

### The kernel (`crates/core/src`), every changed line outside the printer

- `Ctor::field_vars`, `Closure::open`, `Value::var_unmarked`
  (SW-7732): helpers for the elaborator, called by nothing in the kernel.
  `field_vars` reads `Ctor::field_sorts`, which the kernel computes itself
  and recomputes for trusted groups. The kernel still derives every proof
  mark from a sort it worked out and refuses a term whose mark differs, so a
  wrong mark in the elaborator's values can make it build a term the kernel
  refuses, never one it wrongly accepts.
- `Transparency::forget_from`: removes forgotten definitions from the
  transparency set when a retry rewinds, so a reused number can't inherit
  one. It only shrinks what may unfold.
- The registry: `Bytes`, its operations, `Byte`, `Host.Wire` and `%host`
  are names the prelude binds as it loads; a user's file can't bind them.
  The kernel's evaluator has no case for any of them: it computes `Bytes`
  by the library's definitions. `Files` and its nineteen entries are gone
  from the registry with nothing left referring to them.
- No new `assume`, axiom or trusted admission in the library that night.
- **`docs/core.md` is still right** for the kernel: it never described
  `Files`, `IO`'s operations or `Bytes`, and the proof-marks section
  describes the kernel's side, which didn't change. Its two edited lines
  (`E-PARTIAL`, a handler round a partial computation) are about the
  elaborator and were not checked against the code.
- The printer (`pretty.rs`, 374 lines) is display only; see finding 1.

### Natives against their definitions (a second agent's reading and probes)

The only new natives are the sixteen `Bytes` ones; JSON number reading,
`SafeNat`, `SafeInt` and `Nat/Digits` are Stitchwort code. Each native was
read against its definition, and 13 lines of edge cases (slices with start
past end and 2^70 indices, `find` with an empty or over-long needle,
surrogates, truncated and overlong UTF-8, a slice cut mid-character, U+0000
and astral characters), 76 JSON number texts and the 2^53 boundary printed
the same on the reference runner, the machine, `--native` and `--js`;
17 `byComputing` theorems stating the printed values check, so the kernel
agrees. Not exercised: `--optimize`, a built executable, `Host.Wire` through
host operations.

### The cache (a second agent's reading and probes)

SW-7904 adds records in sessions with no cache key and changes no key and no
check on a hit; SW-7900 and SW-7655 cut a failed attempt's helpers before
the next attempt, so a record holds the final attempt's checked
declarations. Three projects: records written beside a file with a syntax
error, then the dependency changed so four theorems became false (all four
refused, and by `--verify-cache`); two retried bodies cached and their
dependency changed (both refused); `--only` (says what wasn't checked,
writes no namespace entry).

### What a proof may rest on

All refused, each with the expected code (`f1.sw.txt`, `f2.sw.txt`):

- `rewrite`: a rewrite leaving `0 = 1`; an equation about `low <= high`
  against a goal testing `high <= low`; the step into `if ok:` claimed for
  the `else` branch; `rewrite … at` on a hypothesis about the other order.
- `cases` with an empty type nearby that makes nothing impossible: an
  `Option Empty`, a `List Empty`, an `Empty -> Nat`, a result and a record
  holding one, `¬ (1 = 2)`.
- `cases` into a helper (SW-7731): a helper that throws two refusals,
  claimed to throw one.
- `arithmetic` with records' proof fields (SW-7655): one record's fact
  claimed of another, and a field's fact reversed.
- **Abstract types**, which the elaborator and not the kernel guards
  (`abstract-*.sw.txt`): from outside the home, `arithmetic`, `cases`,
  `rewrite` into a sealed function's `if h:`, `cases` through one's own
  helper that calls a sealed function, a named `match` on the sealed test,
  and two dials called equal from their readings were each refused. The one that passed,
  `byComputing` on a closed call, is the documented rule (D3868).

### Generated terms

- Derived `==`, order and `T.ext` with proof fields (SW-7726, SW-7918;
  `d1.sw.txt`): data after a proof field, two proofs between data fields, a
  proof in each constructor, a type parameter, proofs only, a `∀` proof
  field. `==` told apart every pair differing in data; `T.ext` without one
  of its data hypotheses, and `(a == b) = True` for unequal values, were
  refused.
- `@[json]` (`j1.sw.txt` to `j4.sw.txt`): two fields or two constructors
  with one JSON name, and a field named as the tag, are refused at the type
  (`E-MARK-NAME-CLASH`). `Option (Option Text)`, lists of options, a key
  with quotes, a backslash, U+0000 and an astral character, and text with
  the same, come back as written. 2^53 is refused for a `SafeNat`, as is a
  key given twice.

### Retries

- SW-7790 and SW-7869 settle a named condition's literals early only after
  a body has failed, and settle them to what they would have been at the
  end; the statement is elaborated before the body and isn't retried.
- SW-7900: read `forget_failed_attempt`, `rewind_globals` and
  `forget_numbers_from`; a retry elaborates the whole body again after the
  unknowns and the notes naming forgotten numbers are cleared. A stale
  number that survived would give a term the kernel checks as it stands, so
  the risk is a body that means something other than written, not a false
  theorem; none was found, and none was hunted with a program built to
  provoke one.

### Narrowing

No program accepted by batch 3 and refused by main was found, beyond the
three known. Batch 28's check has every accept example and `tools/fmt`
(`--no-cache`) passing. Added here: 18 and 14 AoC namespaces in two runs,
the proof-heaviest
(`Year2021.Day12.Proofs`, `Year2025.Day02.Proofs`, `Year2026.Day09`,
`Year2024.Day06.Proofs`, `Year2026.Day04.Periodicity.Proofs`,
`Year2018.Day03.Proofs`, `Year2026.Day06.Proofs` and what they import),
check on main's compiler; and `n1.sw.txt`, twelve programs aimed at the
second tries (many records in scope for `arithmetic`, a later closer after
`arithmetic` fails, a costly unused hypothesis), gives on main a subset of
batch 3's errors.

## What wasn't covered

- **The runtime's handler code** (`crates/rt/src/direct/handlers.rs`, +910;
  `handlers/partial.rs`, +722; `lower.rs`; `effects.rs` in the elaborator,
  +538). A mistake there makes a program run otherwise than the kernel
  computes it. Nothing in this audit compared the runners on handler
  programs. This is the part most worth a second audit.
- `Host.Wire`, `IO.host`, the network code, `files.js`: what the host is
  trusted to do.
- `auto.rs` (+1084), `counterexample/` (+870), `queue.rs`, `module.rs`'s
  ordering of marked types, `scope.rs`, `abstract_types.rs` (probed, its
  diff not read line by line).
- The statements of the new library theorems (`Http/ReaderLaw.sw`,
  `Json/RoundTrip.sw`, `Bytes/Lossy.sw` and the rest): whether each says
  what its name claims. The kernel checked their proofs.
- The whole of AoC and the roguelike on main without the cache: not run
  since Overmind's rolling check stopped on 23 Dec. It is the one check
  that would settle narrowing for real code.
- `check --jobs`' interface entries and stated theorems: unchanged that
  night, not probed.
- A program built to leave a stale definition number across a retry.

## SW-7911

Eleven files in `examples/soundness`, one false statement each, with
snapshots: four with `rewrite`, six with `cases`, one with `arithmetic`. The
snapshots are batch 28's compiler output with the summary line removed; the
same method reproduces `fake-decision`'s snapshot byte for byte. No test run
made them, so the batch's check is their first.
