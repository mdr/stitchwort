# Casts at unknown numbers (SW-4658)

**Status:** diagnosis, 31 December 2026. Nothing was built, and nothing needs to be: what the
ticket reports has checked since 23 November 2026.

**The report.** [sealed-theorems.md](sealed-theorems.md) §3.1 found that a cast didn't compute at
a variable: `castTo n 5 = 5` was `E-REFL`, though `castTo 3 5 = 5` checked. A cast moves a value
along an equation between types. The checker used to look inside the equation's proof, and that of
`n + 0 = n` goes by induction, so it never got to the end of it.

**Now.** [Rule K](../core.md#the-equality-rule) (D3721, SW-4673) went in the day after. A cast into
data computes when the two ends of its equation are equal by computing, and its proof isn't looked
at. This checks (run on this branch, as is all below):

```stitchwort
import Std (Nat)

def castTo (n x: Nat): Nat := J (y p => Nat) x (n.addZero).flipped

theorem openCast ∀ (n: Nat): castTo n 5 = 5 := byComputing
```

**What a user can still meet** is a cast whose ends are equal only by a theorem. With a list that
has its length in its type, and `row.as to same` for the cast of `row`:

```stitchwort
type Row: (width: Nat) → Type =
  | End: Row 0
  | Cell [width: Nat] (value: Nat) (rest: Row width): Row (width + 1)

def Row.sum [width: Nat]: (row: Row width) → Nat
  | End => 0
  | Cell value rest => value + rest.sum

def Row.as [from: Nat] (row: Row from) (to: Nat) (same: from = to): Row to := J (width _ => Row width) row same
```

`(row.as (n + 0) n.addZero.flipped).sum = row.sum` is `byComputing`.
`(row.as (m + n) (Nat.addComm n m)).sum = row.sum` isn't: `n + m` and `m + n` are equal by
induction, not by computing. One lemma about the cast, for any two widths, answers every such case:

```stitchwort
theorem Row.asSum ∀ [from: Nat] (row: Row from) (to: Nat) (same: from = to): (row.as to same).sum = row.sum :=
  J (width equal => (row.as width equal).sum = row.sum) byComputing same
```

I made this program up. I didn't search the repository for one that ran into it.

**Lean does the same.** For a type with one constructor such as `=`, its kernel takes the
proof `e` and, "if possible", converts it "to the default constructor. For example, if `e : a = a`,
then this method returns `eq.refl a`", and does so only where the two types are equal by computing
(`to_cnstr_when_K`, called from `inductive_reduce_rec`, in
[src/kernel/inductive.h](https://github.com/leanprover/lean4/blob/master/src/kernel/inductive.h),
read 31 December 2026). So a cast from `n + m` to `m + n` stays stuck there too. I read the source
and didn't run Lean.

**The choices**

| Choice | Cost | What it could unsoundly allow |
|---|---|---|
| **Leave it** | None | Nothing new |
| **Drop a cast whose type is the same at both ends** (`J (_ _ => Nat) 5 h` for `h: n = m`) | A small kernel rule, and a test of the motive at each stuck cast | Nothing that I can see: the value has the same type before and after. It wouldn't help `Row`, whose type changes, and ordinary code has no reason to write such a cast |
| **Drop a cast along any proved equation** | A small kernel rule | Too much. Under a false hypothesis `h: Nat = Text` a number would be a `Text` with no cast in between, so computing would no longer keep a term's type, and checking might not end. The checker can't tell a false hypothesis from a true one |

**Recommendation:** leave it, and close SW-4658 as done by SW-4673. The original case is held by
`examples/accept/sealed-theorem-cast.sw` (at a number) and
`examples/accept/proof-irrelevance-05-rule-k.sw` (at a variable, along a hypothesis).
