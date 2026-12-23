# SW-7651: review of the word bound on `rewrite repeatedly`'s reads

Fable, 23 Dec 2026, independent of the builder (Opus). Branch `lane/SW-7651`
at `02197106c4` (code in `d09b2a3ce9`). No code was changed by this review.

**Verdict: merge.** Nothing that checks on main was found to fail, or to
check with another term or message. One more shape of the SW-7616 hang
turned up, in plain `rewrite` as well (finding 1); it is not new and wants
its own ticket.

## What was compared

Main's compiler of 17:50 (`sw-papers/stitchwort`) against the branch's,
rebuilt from the branch head for this review (the binary in `target/release`
was older than three of the sources). Each at the normal limit and with
`STITCHWORT_READ_WORDS=3`, under `capped-ns.sh 1500`. Probes are in
`docs/reviews/SW-7651-probes/` (`.sw.txt`; copy to `.sw` to run).

- `repeatedly.sw.txt`: 50 `rewrite repeatedly` theorems with numbers of
  10^23 in calls left as calls (`twice 2`), and `gap 23`, which passes the
  real limit in milliseconds. Rules that enable each other in both orders,
  a rule that matches only the computed form (`a * a` against `alias a`), a
  copy hidden as a literal or as `twice (1 + 1)`, the same rule twice, two
  rules for one left side, a rule under a binder, `<-`, `at`, `then`,
  `then ?`, false claims, a rule that never applies. `check` messages and
  `dev term --type` of all 50 are byte-identical between main and the
  branch at the normal limit, and between main at either limit.
- At the forced limit the branch differs in three, all towards accepting
  more: `r03`, `r04`, `r05` (`k: inc a = c` in `wrap a + twice 2 = …`) are
  `E-REWRITE-REPEATEDLY` on main and check on the branch, with a term the
  kernel takes (`J (x' _ => x' + twice 2 = c + twice 2) byComputing
  (Eq.flipped k)`). Main reads the goal computed, where `inc a + twice 2`
  has become `a + 2000…001` and the rule has nothing to match; the branch,
  past the limit, looks as written first and finds `inc a` in `wrap a`.
  The other 47 are identical.
- `huge.sw.txt`: 20 theorems about `past 40 3 n`, on the branch only, one
  at a time with an 8 s limit: 13 finish in about a second, 7 hang
  (finding 1).

No test binary was built (the machine was busy; the brief preferred probes).

## Findings

### 1. Medium, not a regression: a rule about something else, beside the huge call, still hangs

After the test file's `past`:

```
theorem u17 ∀ (n a: Nat) (j: a * 1 = 3): past 40 3 n + a * 1 = past 40 3 n + 3 := rewrite j
theorem u20 … := rewrite repeatedly [j]
theorem u14 ∀ (n a: Nat) (h: past 40 3 n = 3) (j: a * 1 = 3): past 40 3 n + a * 1 = 6 := rewrite repeatedly [j, h]
theorem u15 … := rewrite j, h
theorem u10 ∀ (n a: Nat) (h: past 40 3 n = 3): past 40 3 n + a * 1 = 3 + a := rewrite repeatedly [Nat.mulOne a, h]
theorem u8  ∀ (n m: Nat) (h: past 40 3 m = 3): past 40 3 n + 1 = 4 := rewrite repeatedly [h]
```

- `u17` is plain `rewrite`, so this was already there after SW-7616 and my
  first review missed it: its probes only had rules about the huge call
  itself or about a variable (`j: a = 3`, which is fine: `u13`, `u19`).
  The trace stops after "round trip: the motive gives the goal back" for
  `a * 1 = a`: the left side is cheap to read, so the check for a hidden
  copy goes on to unfold the motive, without a bound.
- The order matters: `[h, j]` and `rewrite h, j` check (`u16`, `u18`),
  since the call is gone before `j` is tried; `[j, h]` hangs.
- `u8` is the stated design: a rule that isn't there as written is passed
  over in the first pass (0.2 s), then the usual read runs in the second.
  So a rule that never applies, which ought to be `L-REWRITE-UNUSED` or
  `E-REWRITE-REPEATEDLY`, hangs instead.
- `u11` (`Nat.mulOne` with its unknown) is the known limit for rules with
  unknowns.

### 2. Note: past the limit the result can differ from below it

`r03`-`r05` above. It is in the accepting direction and the kernel checks
the term, so nothing is lost; but whether such a goal checks now depends
on which side of `READ_WORDS` its read falls. Worth a line on the ticket.

## The brief's questions

- **`AsWritten::Absent` as `E-REWRITE-NOTHING`.** Only where
  `written_only` is set, the pass in which the usual path answers the same
  for anything but `First::Kept`. With a hidden copy (`r08`, `r10`, `r20`,
  `r23`: a literal, `twice (1 + 1)`, the unfolding written out, `gap 22`)
  the rule is found in the later pass and the terms match main's.
- **`goal_keys` without the computed goal.** `r01`, `r02`, `r26`, `r31`,
  `r32`, `r39`, `r42`-`r44` have a rule whose key is only in the computed
  form; all behave as on main at both limits. Not proved by reading: I did
  not open `goal_keys`.
- **The shared read going stale.** `unread` is dropped whenever the goal's
  version changes, in the same block that rebuilds `present`, and a rule
  that fills the cell and fails leaves the goal as it was. Chains of two
  and three rules in both orders (`r04`-`r07`, `r11`, `r24`, `r30`,
  `r33`-`r35`, `r38`, `r50`) agree with main.
- **`forced_key` against the unfolded read's key.** `r20`-`r22` put
  `past 1 B n` against its unfolding written as an `if`, in both
  directions, at the forced limit: same as main.
- **`own_computed`.** It rests on `written_without_unknowns`, as in
  SW-7616: any unknown in the written form sends it to the old read.
- **False goals.** `r12`, `r16`, `u4` and the rest are refused as before;
  the new code only chooses where to look, and the term goes to the kernel.

## Not checked

- The new tests, and the tests failing without the fix (no test build).
- `goal_keys` and `Present` by reading; std or examples at the forced
  limit; the LSP and wasm.
- One oddity seen on main and branch alike, not looked into: `r42`
  (`k: f (a * a) = c`, goal `f (alias a) + gap 23 = c`) checks while
  warning that `k` never applied.
