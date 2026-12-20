# SW-7343 with SW-7352: review of catch-all facts in lifted helpers

Opus review lane, 20 December 2026, of commit 75f1a6d109 on `lane/SW-7343`.

## Verdict

**Sound, and inert for programs that check today. Merge after one small
fix**: a local definition with facts plus a second refused helper in the
same arm ends in a false `E-DUPLICATE` (§5.1). One follow-up to file: the
given-up local definition leaks into `uses --unused` and `--dead` (§3).

- Q1, trust: nothing new is trusted. The motive, the helper's type, its body
  and the call that passes `Trivial` all go through the kernel. Seven probes
  built to make a fact lie are refused, with the same message as on `main`.
- Q2, programs that check today: every new branch is reached only through
  `MarkRetries`' sets, which fill only in `local_retries` after `preadmit`
  and `declining` have both given up. Hashes and examples are unchanged.
- Q3, given-up helpers: they don't change other declarations' hashes,
  `axioms`, `audit`, `test`, `build --js` or the check cache. They are
  acceptable as `%` names. A given-up **local definition** shows up in `uses`.
- Q4, no narrowing: nothing is refused that `main` accepts. The reject
  example's message is the same on `main` (`E-AUTO-STUCK`, `n ≠ 4`).

## 1. Is every piece kernel-checked?

- **The motive** `{key}.%apartJ : Nat → Prop`, `y => NumCase(y, [kᵢ => Void],
  Unit)`. It is declared with `kernel::declare_def` and defined with
  `kernel::define_group`, so the kernel checks it like any other definition.
  It is closed, and source can't name it.
- **The helper's type** (`with_facts`): the fact binders sit after the `k`
  capture binders. `Var(k + j - 1 - position)` is the capture's index under
  `k` binders plus the `j` facts before this one, which is right. The kernel
  checks the type in `declare_helper`.
- **The helper's body** (`facts_body`): a `NumCase` on the capture at the
  root of the case tree, under every leading lambda. Each `kᵢ` arm is an
  empty `Case` on the fact, whose type reduces to `M kᵢ ⇒ Void`. In the
  default arm the kernel puts the mark back itself. `define_group` checks all
  of it, case-tree rules included. The run body, the twin and
  `capture_seeds` are skipped for such a helper, so nothing runs that the
  kernel didn't check. Skipping them only trusts less.
- **The call**: `Trivial` is appended to the arguments and sits in the
  owner's (or the outer helper's) body, which the kernel checks when that is
  defined. `Trivial : M x` holds only if the kernel reduces `NumCase(x, …)`
  to its default. For a neutral `x` it does that only when the kernel's own
  `Apart` mark on `x` excludes every arm (`Apart::excludes`). The
  elaborator's `marked_captures` only picks what to try; it cannot make the
  call pass. So the trust is the same as for an `auto` proof of `n ≠ 3`
  written directly in the arm today: the kernel's marks.

**Probes that try to make it lie** (`scratchpad/SW-7343r/p/L1…L7.sw`): each
is refused, with the same message on the lane's binary and on `main`'s.

| Probe | Attempt | Lane and `main` |
|---|---|---|
| L1 | a lambda parameter shadows the marked `n` | `E-AUTO-STUCK` |
| L2 | `\| 3 \| 4 \| _`, inner needs `n ≠ 5` | `E-AUTO-STUCK n ≠ 5` |
| L3 | the mark is on `m`, inner needs `n ≠ 3` | `E-AUTO-STUCK n ≠ 3` |
| L4 | `let n := 3` shadows it | `E-AUTO-FALSE 3 ≠ 3` |
| L5 | an inner `match k with \| n =>` rebinds `n` | `E-AUTO-STUCK` |
| L6 | a local definition's own parameter `n` | `E-AUTO-STUCK` |
| L7 | a local definition defined before the split | `E-AUTO-STUCK` |

These are refused by the elaborator before the kernel sees them. The kernel
argument above is what covers a wrong call the elaborator might build. I
found no path where `Trivial` reaches the kernel against an unmarked or
wrongly marked argument and is accepted.

## 2. Programs that check today

- **`keys`**: `taken` is extended only in `local_retries`' `marks` closure,
  that is, only after `want_refused` has added a span. The new check is
  guarded by `!taken.is_empty()`, so numbering is the same as before
  whenever no retry happened.
- **`wants_facts`** (in `resolve_batch`, `reuse_helper`'s exclusion, and
  `local.rs`'s `preadmit` exclusion) and **`proofs_in_place`** (in
  `inline_proof`) read only `facts_wanted` and `proofs_in_place`. These are
  filled only by `want_refused`, under the same closure.
- **What runs in every program**: `note_refused` pushes to `refused`, and
  the `local_helpers.retain` after a refused group runs too. `refused` is
  inert until `marks` fires. The `retain` drops only the ids of a group the
  kernel just refused (never `Final`, so `reuse_helper` would never reuse
  them). On `main`, a refused local definition that a later attempt lifts
  again ends in a duplicate-name error at `bind_local_helpers`, and one that
  isn't lifted again binds an undefined definition into scope. So no
  program that checks on `main` can depend on the dropped entry.
- **SW-7363's shape** (`| _ => apart n`, a trial declaration refused and
  then recovered): the lane prints the same `kernel refused (not yet
  declared)` line as `main` and checks. The proof refusal is pushed to
  `refused` and goes no further.
- **Order in `local_retries`**: `marks` comes after `preadmit`'s admitted
  arm and after `declining`. Any declaration that `main` gets through by
  another attempt still gets through that way first, and its terms are
  unchanged.
- **Messages of programs that fail today** can change when they take the
  retry. The reported error is then the retry's. For the probes I ran it is
  the same, or the program now checks (H1 to H10, PA to PF), apart from
  §5.1.

## 3. Given-up helpers left in the environment

What I checked, on the accepted example plus a downstream namespace `E2`
that imports `localDef` and `oneArm` (`scratchpad/SW-7343r/e`):

- **Hashes of other declarations**: no effect. The given-up helpers are not
  referenced, and `declhash` hashes what a declaration mentions. The
  snapshot lists them (`%match1 <none>`), which is honest.
- **`axioms`, `audit`, `test`, `build --js`, `doc`**: unaffected (`audit`:
  31 passed).
- **Check cache**: unaffected. Checking `E` and `E2`, then rechecking after
  touching each, worked, and `eval E2.both 7` gave 2. The `def_records`
  and `proof_records` tests pass.
- **`uses`: a visible leak.** `uses --unused E` lists `E.localDef.go` as
  unused, and `--unused --dead` lists it twice. The refused copy has the
  same name as the real one, and nothing refers to the refused copy. A
  control with a plain local definition lists nothing on either binary.
  `%match` helpers don't show up, since `uses` hides `%` names.
- **The same name declared twice**: the kernel holds two
  `Main.localDef.go` (the refused one, `<none>`, and the real one). The
  scope binds the real one, so a later declaration that names it gets that
  one.

**Can they stay?** Given-up `%` helpers can: they are unreachable and
invisible. The given-up local definition should be hidden from `uses`
(skip definitions that are not `Final`, or skip names the scope doesn't
bind), or removed. That is a small follow-up, not a merge blocker.

## 4. No narrowing (D3688)

Every new branch runs only after an attempt has already failed with
nothing else left to admit. Programs that fail on `main` either still fail
or now check. Nothing that checks on `main` is refused. The reject
example's message is the same on `main`.

## 5. Findings

### 5.1 Bug: a local definition with facts, retried twice, gives a false `E-DUPLICATE`

Reproducer (`scratchpad/SW-7343r/p/K1.sw`, `localGo`):

```
def apart (n: Nat) [auto ok: n ≠ 3]: Nat := n

def localGo (c: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    def go (k: Nat): Nat := apart n + k
    go 1 + (match c with
      | True => apart n
      | False => 2)
```

- **Lane**: `[E-DUPLICATE] K1.localGo.go is the name of a local definition
  and of a declaration`. Both labels point at the same `def go`.
  (`main` gives `E-TYPE-MISMATCH`.) A local definition with facts on its
  own (`K2.goOnly`) and two matches (`K3`) both check on the lane.
- **What happens** (from `STITCHWORT_KERNEL_DEBUG`):
  1. Attempt 1: `go` is refused, and its entry is dropped from
     `local_helpers`.
  2. Attempt 2: `go` is lifted with facts and defined, and pushed to
     `local_helpers`. Then `%match1` is refused.
  3. Attempt 3: a helper that wants facts is drafted afresh each time (not
     preadmitted, not reused), so `go` is lifted and pushed again. Attempt
     2's entry is still there, and `bind_local_helpers` meets the key twice.
- The same path declares `localGo.go.%apart1` twice, which is what
  `no_helper_twice` guards against.
- **Fix**: when a helper that wants facts is pushed to `local_helpers`,
  drop the entry with the same key first:
  `self.decl.local_helpers.retain(|(k, _, _)| k != &local.key)` before the
  push in `resolve_batch`. Alternatively, in `marks`, drop every entry
  declared by the given-up attempt. The `%apart` motive also needs a name
  that doesn't repeat across attempts: number it past `taken`, as `keys`
  does. Add `localGo` to the accepted example. Small enough for the build
  lane; I didn't make the fix here, since it needs a rebuild and a snapshot
  re-record.

### 5.2 Follow-up: given-up local definitions in `uses` (§3)

### 5.3 Note: the `hash_stability` sample

`test:one` runs `hash_stability::examples` at the broad sample, every 4th
file, in 27 s. I also ran it with `EXAMPLES=` set to the catch-all,
literal, text-pattern, nested-match, lift, local-def, char, number and
apart families, which runs every matching file, and it passed. The full
`examples` set is left to the verifier.

## 6. Tests run (all passed)

Each was run on its own, with `STITCHWORT_TEST_THREADS=2
NEXTEST_TEST_THREADS=2 nice -n 19`.

| Command | Result |
|---|---|
| `task test:example NAME=catch-all,literal-match,text-pattern,nested-match,lift,local-def` | 7 passed |
| `binary(library)` `hash_stability::(prelude\|examples\|projects)` | 4 passed |
| the same, `examples` only, with `EXAMPLES=` set to the families in §5.3 | passed |
| `binary(running)` `examples::soundness` (all of it) | passed |
| `binary(elaboration)` `admitted\|number_patterns\|chars\|nesting` | 54 passed |
| `stitchwort-elab` `scan_tests::\|undo::tests::` | 17 passed |
| `binary(projects)` `def_records\|proof_records` | 43 passed |

Probes (in `scratchpad/SW-7343r`), each run on the lane's binary and
`main`'s:

- `L1`…`L7`: trying to make a fact lie.
- `R1`: the reject example.
- `K1`…`K3`: SW-7363's shape, and the duplicate bug.
- `e/`: the tools and the check cache.
- `f/`: the `uses` control.
- The lane's own `H1`…`H11` and `PA`…`PF`: they all check on the lane,
  except `H11` (recursive, not covered), whose message is identical to
  `main`'s.
