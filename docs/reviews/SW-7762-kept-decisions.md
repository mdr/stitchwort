# Review: SW-7762 and SW-7755, a decision that is a call, and `arithmetic` on an unnamed `||` being false

Branch `lane/SW-7762`, commits e343f36017 (SW-7755) and 11cddf05c1
(SW-7762), reviewed 23 Dec 2026 on Fable. Paper lane: no builds. Programs
were run with the lane's compiler and the std of 11cddf05c1, and with a
compiler of main.

The lane's compiler was built at 22:55 and the sources carry the commit's
time, 23:06, so I confirmed by behaviour that it has all three changes: the
commit's `Tiny` theorems check, `arithmetic` reads the new facts, and the
three-sided notes appear.

## Verdict

**Merge.** No probe turned a refusal into an internal error, made a proof
that checked fail, or ran slower. The findings are a note that gives wrong
advice for a disjunction, a limit of SW-7755 the docs don't state, and small
points.

| # | Severity | Part | Finding |
|---|---|---|---|
| 1 | low | notes | For a stuck side under an `∨` in a statement, the note says to state each side as a hypothesis of its own, which changes the statement |
| 2 | medium, a limit not a regression | SW-7755 | In an `else if` chain, only the first condition's `else` knowledge is found |
| 3 | low | `kept_call` | It is computed for all seven arguments and used for one |
| 4 | low | messages | Two `cases` messages got harder to read |
| 5 | note | `kept_call` | What it still doesn't reach; what I couldn't reach |

## 1. The note for a side under `∨` (low)

```
import Std (List, Nat)

def orOuter (xs: List Nat) (i x: Nat) (h: i >= xs.length ∨ (x < 3 ∧ xs.getLt i = x)): Nat := 0
```

```
knowing that an earlier side, `xs.length ≤ i`, is false would settle it, but each side is a proposition on its own
Note: state each side as a hypothesis of its own, `(h: …) (k: …)`, or as `… → …`
```

The label is true. The note's first offer isn't: `(h: i >= xs.length) (k: …)`
says both hold, where the statement says one does. `SEPARATE_HYPOTHESES` is
right only when every side on the way is an `∧`. Where the stuck side, or an
earlier one that settles it, is under an `∨`, offer only the implication
(`¬(i >= xs.length) → …`).

The other reworded notes were true in every program tried:

- "leave out the name … each side then knows the ones before it": the
  commit's three rejected definitions without the name all check, and so do
  the mixed `i >= xs.length || (x < 3 && xs.getLt i == x)` and
  `i < xs.length && (x < 3 || xs.getLt i == x)`.
- "the side before it, `i < xs.length`, would settle it" for
  `if h: x < 3 || (i < xs.length && xs.getLt i == x)`, and "an earlier
  side" for the three-sided `∧` in a statement.

One case gets no hint, as before: `(h: i < xs.length ∧ (x < 3 ∨ xs.getLt i =
x))`. The nearest side is an unnamed `∨`, so `outer` is never looked at and
the note is the general "establish it first".

## 2. An `else if` chain knows only the first condition (medium, a limit)

```
import Std (List, Nat)

def two (xs: List Nat) (a b x: Nat): Nat :=
  if a >= xs.length || xs.getLt a == x then 0
  else if b >= xs.length || xs.getLt b == x then 0
  else xs.getLt b
```

`E-AUTO-STUCK`: can't decide `b < xs.length`. With `xs.getLt a` in the last
branch instead, it checks, which is new. So the `else` of the first
condition is read and the `else` of the second isn't. Main refuses both, so
nothing regressed, but `docs/syntax.md` and the example say the `else`
branch of such a condition knows neither side, with no mention of a chain.
I didn't find the cause. A guess: the second condition's right side is
proved with the first's facts in scope, and its branch no longer has the
shape `bool_form` reads as `IfOr`. Worth a ticket and an example.

## 3. `kept_call` runs for every argument (low)

```rust
let a = match self.kept_call(g, tr, a, under).filter(|_| k == 2) {
```

`kept_call` scans every subterm of each of the `if`'s seven arguments
against every scrutinee, branches included, and builds nothing only because
the closure isn't run. Test `k == 2` first. I measured no slowdown (the
probes take the same time on both compilers, under a second), but the
branches of a large `if` are scanned for nothing.

It is not "tried last" in the sense of having a fallback. For a decision
that isn't a record and has a scrutinee inside, its result replaces the
usual generalisation, and an error from it is the answer. That is right
where the proposition mentions the scrutinee (the usual result was
ill-typed there, as main's refusals show). A decision that mentions the
scrutinee while its proposition doesn't would now take this path too. I
couldn't write one.

## 4. Two messages are harder to read (low)

A false statement about the commit's `Tiny`:

```
theorem wrong ∀ (n: Nat) (tiny: Tiny) (found: Tiny.ofNat n = Some tiny): tiny.value = n + 1 := cases
```

The counterexample and the goal are as on main. The note that names what
`tiny` became now prints the carried record:

```
`tiny` is replaced by `{ value = n, ok = { Std.Decidable.yes byComputing | sound = e => ….sound (e transported along …), complete = h => … h transported along (byComputing transported along case) }.sound byComputing }`
```

Main printed `ok = (Std.Decidable.yes byComputing).sound byComputing`. A
proof field could be shown as `…` here.

A condition of two calls inside one function, split twice:

```
def fits (a b: Bool): Bool := a && b

type Pair2 = { value: Nat, ok: fits (isSmall value) (isOdd value) = True }

def Pair2.ofNat (n: Nat): Option Pair2 :=
  if h: fits (isSmall n) (isOdd n) then Some { value = n, ok = h } else None

theorem byCases ∀ (n: Nat) (p: Pair2) (found: Pair2.ofNat n = Some p): p.value = n := cases
```

Both compilers refuse with `E-TYPE-MISMATCH`. Main: "expected `fits (isSmall
n) (isOdd n)`, but this has type `True = True`". Now: "… but this has type
`if n <= 3 then True else False`", a `Bool` where a type is named. Still a
refusal, not an internal error.

## 5. `kept_call`: reach, and what I couldn't test

Now checked, refused on main:

- the commit's `Tiny.ofNatKeeps` and `Tiny.ofNatTakes`;
- two `if`s on the same call, one inside the other
  (`if h: isSmall n then (if k: isSmall n then … )`);
- the `if` under a binder, `xs.map (k => Tiny.ofNat m)` with `cases` on
  `[x, x]`: so `under > 0` builds a well-typed term.

Still refused, with main's message: `if h: isSmall n && isOdd n` with the
field `(isSmall value && isOdd value) = True`. That is the natural next
case.

The de Bruijn arithmetic (`under + 2`, `depth + under - 1 - level`, the
`Term::Var(u - inner + 1)`) is `transported_inside`'s, line for line, which
is in use. Differences: any scrutinee counts, not only a decision's test,
and `holds` is a projection of the call.

Two scrutinees inside one decision: by reading, `x` has every scrutinee
replaced while the carried equation replaces only the first found, so the
term would be ill-typed and the kernel would refuse. `transported_inside`
has the same shape. I couldn't reach it: a user's `match isSmall n, isOdd n
with` doesn't keep the proposition (its refusal is the same on both
compilers), and `cases` splits one scrutinee at a time. If a caller ever
generalises two scrutinees with `keeps_proposition`, this needs a guard:
return `None` when a second scrutinee is inside.

## `arithmetic` and the new facts

- The two lemmas say what their docs say: `ifOrFalseTest` gives `d.holds =
  False` from the `if` being `False`, and `ifOrFalseBranch` gives `no
  (refute …) = False`.
- `(i >= xs.length || xs.getLt i == x) = False` now gives `i < xs.length`
  and, with that, `xs.getLt i ≠ x`. Both check; main refused the first.
- A goal that doesn't need them is still proved with them in scope, in the
  same time.
- Six such conditions nested, with `arithmetic` and `auto` goals in the
  last branch: the same results and times on both compilers.
- I found no goal that was proved and now runs out of budget. Each such
  hypothesis adds one inequality and one disequality. By the documented
  rule a disequality is split only when the goal fails without it, so a goal
  proved before is proved before any split. I didn't check that rule in the
  code.
- A failing `arithmetic` now lists these facts and their atoms, so its
  message is longer. The integer model it prints can break a listed
  disequality (`xs.getLt i = 0, x = 0` beside the fact `xs.getLt i ≠ x`).
  Main does the same for a plain `(k: a ≠ b)`, so that is older than this
  change, only seen more often.

## Not done

No tests or builds. The hash snapshots in the commit were not rerun. Finding
2's cause was not found.
