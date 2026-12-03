# Proposal: `-` for every type that can subtract

**Status:** decided, 3 December 2026 (D3883: lawful; D3884: `Sub` and `Neg`; D3885: prefix
`-x` is stage 2). Stages 1 and 2 (§8) are built: `Sub`, its `Nat` and `Int` instances, and binary `-`
through it; `Neg`, its `Int` instance, and prefix `-` through it. One difference from §3.1: a group with `-` whose type nothing decides still waits
whole for a number type, as before, rather than being built at an unknown type with a `Sub`
obligation. Ticket SW-5539. Written against `main` at `98b18dda4`.
As written, a paper design: nothing here was built or run. Migration cost (hashes, snapshots, sweeps) is
not counted; options are judged by where they end up (D2303).

Related notes: [interfaces.md](interfaces.md) §5.13 and §6.3 (how `+` became `Add.add`; D166
left subtraction out "for now"), [fin-arithmetic.md](fin-arithmetic.md) §5.5 and D315 (`Mod`
got `Mod.sub` because there was no interface), [integers.md](integers.md) (`Int.sub`, the
prefix `-` rule).

## 0. Summary

**The problem.** `a + b` works on any type with an `Add` instance, but `a - b` works only on
`Nat`, `Int`, `Float` and unit types. So AoC 2026 day 3 writes `topRight.minus topLeft` where
it means `topRight - topLeft`, and arithmetic modulo n writes `next.sub prev` beside
`next + prev`.

**The change.** Two small interfaces in std, each on top of the one before:

```
interface Sub (a: Type) = {
  add: Add a,                                        -- parent
  sub: a → a → a,
  addSub: ∀ (x y: a) => sub (add x y) y = x          -- taking away what you added gets you back
}

interface Neg (a: Type) = {
  sub: Sub a,                                        -- parent
  neg: a → a,
  addNeg: ∀ (x: a) => add x (neg x) = zero           -- a thing plus its negative is zero
}
```

`x - y` means `Sub.sub x y` and prefix `-x` means `Neg.neg x`, for every type, found the way
`+` finds `Add.add`. `Nat` and `Int` are instances of `Sub`; `Int`, `Mod n` and `Coords f`
are instances of `Neg` too. `Nat` is not a `Neg`: it has no negatives.

**What it should do.**

- `topRight - topLeft`, `next - prev` and `-step` are accepted on `Coords` and `Mod`.
- Nothing about `Nat` or `Int` changes: `n - m` on `Nat` is still the term `Nat.sub n m`,
  truncating at 0, and `a - b` on `Int` is still `Int.sub a b`. No hash of an existing
  definition moves, no proof is rewritten, and `arithmetic` and `algebra` read the same
  terms as today (expected, from reading the code; stage 1 checks it by comparing hash
  snapshots).
- Generic code can subtract and reason about it: a function over `[auto sub: Sub a]` can use
  `(x + y) - y = x`, which is true for `Nat`'s truncating `-` as well as for `Int`'s.
- A type whose `-` would break that law (a saturating counter, set difference) can't be
  given `-`. That is the cost, and it is the same line `Add` already draws (`Float` has no
  `Add` because doubles break its laws, `numbers.rs:2071`).

The one law in `Sub` is what lets one interface serve both truncating and true subtraction.
The second layer adds only what `Nat` can't have.

## 1. What happens today

All of this is in `crates/elab/src/numbers.rs`.

- **A group has one type.** An arithmetic expression is typed a *group* at a time: a
  maximal tree of `+ - * / %` and prefix `-` gets one operand type `T` (`numbers.rs:5-13`).
- **`+` goes through `Add`; `-` doesn't.** `operator` (`numbers.rs:2059`) sends `+`, `*`,
  `<` and `<=` to their interface's method (`numbers.rs:2099-2105`). Everything else falls
  to a table of built-ins: `-` on `Nat` is `Builtin::Sub` (`Nat.sub`), on `Int`
  `Builtin::IntSub` (`Int.sub`) (`numbers.rs:2148, 2155`), on `Float` `Float.sub`
  (`numbers.rs:2084`). On any other type it is the error "`-` works on `Nat` and `Int`"
  (`numbers.rs:2141-2146`).
- **A group with `-` can't be on a user's type at all.** A `-`, `/`, `%` or prefix `-`
  sets `numeric_only` (`numbers.rs:761-763, 771`), which makes `generic` false
  (`numbers.rs:799-804`), so the group is refused for any type but the numbers, before
  instances are looked at (`numbers.rs:809-812`). The exception is a `new` type declared
  `with arithmetic` (`numbers/quantity.rs`), which has its own rules and isn't touched here.
- **Prefix `-`** is `Int.neg`, or `Float.neg` in a `Float` group (`numbers.rs:2046-2054`).
  A group with a prefix `-` and nothing else to decide it is an `Int` (`numbers.rs:1204-1217`),
  and in such a group only an `Int` or `Float` leaf decides the type first
  (`numbers.rs:1171-1181`).
- **`Nat` and `Int` operators cost nothing.** On `Nat` and `Int`, with no dictionary in
  scope, `+` is built directly as `Nat.add x y` (`numbers.rs:2110-2122`, falling to the
  table at `2147-2163`); with one in scope, the method call finds the library's instance
  and projects its field, giving the same term (`interfaces.rs:1964-1971`). That is why
  moving `+` to `Add` changed no hashes (interfaces.md §5.13).
- **The definitions.** `Nat.sub` is a core built-in (`std/core/Data.sw:25`). `Int.sub a b`
  is `Int.add a (Int.neg b)` (`std/core/Int.sw:38`). `Mod.sub i j` is `Mod.add i (Mod.neg j)`
  (`std/Mod/Mod.sw:95`). `Coords.minus` subtracts each field (`aoc/src/Aoc/Common/Plane.sw:65`).
- **The tactics read terms, not interfaces.** `algebra` (`ring.rs:510, 515-516`) and
  `arithmetic` (`omega.rs:837, 858`) recognise `Nat.sub`, `Int.sub` and `Int.neg` by their
  definitions. The printer shows them as `-` the same way (`crates/core/src/pretty.rs:2416`),
  and shows `Add.add` as `+` by name (`pretty.rs:2469`).

## 2. The interface: three designs

### A. One `Sub`, no laws (Lean core, Rust)

`interface Sub (a: Type) = { sub: a → a → a }`. Every type fits, including `Nat`.

- Lean 4's core does this: `class Sub (α) where sub : α → α → α`, with `Nat`'s instance
  truncating ("If a result would be less than zero, then the result is zero"); the laws live
  elsewhere, in Mathlib's algebra classes
  ([Prelude.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Prelude.lean),
  read 3 Dec 2026).
- Rust's `std::ops::Sub<Rhs = Self>` has an `Output` type and states no laws
  ([docs](https://doc.rust-lang.org/std/ops/trait.Sub.html), read 3 Dec 2026).

Against: generic code over this `Sub` can prove nothing about `-`, so every generic theorem
would need a second, lawful interface anyway. And it breaks with `Add` and `Mul`, which carry
their laws (`std/core/AddMul.sw:10-27`), and with keeping `Float` out for breaking them.

### B. A group only: `Neg` with `-` derived, `Nat` left built in

`x - y` is defined as `x + (-y)` for types with a `Neg`; `Nat`'s `-` stays a special case.

- Haskell's `Num` is this shape: `(-)` and `negate` in one class, either definable from the
  other, with `negate` customarily the additive inverse; the docs say `Natural`'s instance
  "isn't a ring: no element but 0 has an additive inverse"
  ([GHC.Num](https://hackage-content.haskell.org/package/base-4.22.1.0/docs/GHC-Num.html),
  [Numeric.Natural](https://hackage-content.haskell.org/package/base-4.22.1.0/docs/Numeric-Natural.html),
  read 3 Dec 2026). So `Natural` has a `negate` it can't honour. (What its `-` does on
  underflow I couldn't confirm from those pages.)

Against: it brings back the split interfaces.md §5.13 removed for `+`: `-` would mean a
dictionary on some types and a built-in on `Nat`, and no generic function could subtract on
both `Nat` and `Int`. And if `-` were *derived* (`x + (-y)` written out), `Int`'s `a - b`
would become the term `Int.add a (Int.neg b)` instead of `Int.sub a b`: every hash with an
`Int` subtraction would move and the tactics and printer would stop seeing `-`. Mathlib hit
the same thing and keeps `sub` as a field: "Adding `sub` as a field rather than defining
`a - b := a + -b` allows us to avoid certain classes of unification failures"
([DivInvMonoid.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Algebra/Group/DivInvMonoid.lean),
read 3 Dec 2026).

### C. Two layers, each with one law (recommended)

`Sub` over `Add` with `addSub`; `Neg` over `Sub` with `addNeg` (§0).

**Why one law is enough for `Sub`.** `(x + y) - y = x` holds for truncating subtraction
(`Nat.addSub`, `std/Nat/Arith.sw:52`, is exactly it) and in every group. From it and `Add`'s
laws follow, for every instance, `x - x = 0`, `x - 0 = x`, `(y + x) - y = x`, and
cancellation (`x + z = y + z → x = y`). What does *not* follow, and is false on `Nat`, is
`(x - y) + y = x`; that is what `Neg` adds.

**Why one law is enough for `Neg`.** From `addNeg` and `addSub`:
`x - y = ((x + -y) + y) - y = x + -y` (the inner sum is `x`, by `assoc`, `comm` and
`addNeg`). So "`x - y` is `x + (-y)`" is a *theorem* about every `Neg`, not its definition,
and `sub` stays its own field: `Int.instSub.sub` is `Int.sub` itself. Then `(x - y) + y = x`,
`-(-x) = x`, `-(x + y) = -x + -y` and `-0 = 0` follow generically.

**How Mathlib does it, for comparison.** It has the lawless `Sub` (A) plus two separate
lawful notions: `AddGroup` (`a - b = a + -b`, `-a + a = 0`) and `OrderedSub` for truncating
subtraction on `ℕ`, multisets and the like (`a - b ≤ c ↔ a ≤ c + b`), under which
`a + b - b = a` is a theorem
([Group/Defs.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Algebra/Group/Defs.lean),
[Order/Sub/Defs.lean](https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Algebra/Order/Sub/Defs.lean),
read 3 Dec 2026). Design C takes the one fact the two share and makes it the interface's
law, without needing an order.

**What it costs and rules out.**

- A type must have `Add` to have `-`, and three instances (`Add`, `Sub`, `Neg`) to have
  prefix `-`. Each is two fields beyond its parent, which is filled in (interfaces.md §5.8).
- No `-` for types where the law fails: saturating or clamped arithmetic, set difference
  (`(s ∪ t) \ t` isn't `s`). They keep a named function, as `Float` keeps its own `+`.
- No mixed types: `Position.minus` gives an `Offset` (`aoc/src/Aoc/Common/Offset.sw:44`),
  and can't be `-` (§3.4).
- A chain `Add ← Sub ← Neg`, so no diamonds (today only `Ord` has a parent, interfaces.md
  §5.8); a later `Ring` would have to join the chain with care.

## 3. Elaboration

### 3.1 Binary `-`

Add `BinOp::Sub => ("Std.Sub", "sub")` to the `through` table (`numbers.rs:2099-2105`). The
rest of `operator` then treats `-` exactly as `+`:

- On `Nat` and `Int` with no dictionary in scope, the built-in is built directly, as now.
- With a dictionary in scope (or `uniform_operators`), `method_call` finds `Nat.instSub`,
  a record literal whose `sub` field is `Nat.sub`, and projects it: the same term.
- On another type, it's `Sub.sub [sub := d] x y`, or the instance's field projected
  (`Mod.sub i j`, `Coords.minus a b`).

In `Group`, `-` stops setting `numeric_only` and sets a new `subs` flag, which `unsupported`
checks against `Sub` as it checks `adds` against `Add` (`numbers.rs:813-817`). `/` and `%`
stay numbers-only.

**How we'd know:** the existing both-ways test (`crates/driver/tests/elaboration/operators.rs`,
which elaborates with `uniform_operators` on and off and compares terms) extended to `-` on
`Nat` and `Int`; the hash snapshots unchanged.

### 3.2 Prefix `-`

`Node::Neg` (`numbers.rs:2046-2054`) builds `Neg.neg` through the same `method_call` when the
group's type isn't a number; on `Int` and `Float` it builds today's terms.

The group rules change in one place. Today, with a prefix `-` in the group, only an `Int` or
`Float` leaf decides the type in pass 1, and otherwise the group becomes `Int`
(`numbers.rs:1171-1181, 1204-1217`). New: a leaf whose type is not a number and has a `Neg`
instance decides it too. So with `step: Coords f`, `-step` and `here + -step` are on
`Coords f`. Everything else is as today: `-n` with `n: Nat` is still the error "this `-`
needs an `Int`", and `-5` on its own is still an `Int`.

### 3.3 Literals and unification

Nothing changes. A numeral is still only a `Nat`, `Int`, `Float`, `Fin` or unit type
(`numbers.rs:379`: "for another type's zero or one, write `Add.zero` or `Mul.one`"), and a
group still gets one type by the same ladder. So `i - 1` with `i: Mod n` is still refused,
for the `1`, not the `-`: mstksg's `(next - prev - 1) + 1` in `Finite 6` needs literals on
`Mod` as well, which is a separate small design (see "Tickets to file").

### 3.4 Not mixed types

Rust's `Sub<Rhs>` with an `Output`, and Lean's `HSub α β γ`, let `Instant - Instant` be a
`Duration`. Here a group has one type by construction (`numbers.rs:5-7`), and that rule is
what makes literals and error messages in arithmetic predictable. Lean pays for `HSub` with
default instances and out-parameters. `Position.minus` stays a named method.

### 3.5 Hashes, printing, errors

- **Hashes:** none of an existing definition should move (§3.1). New definitions only.
- **Printing:** `pretty.rs:2469` gains `Sub.sub` as `-` and `Neg.neg` as prefix `-`, so a
  generic goal prints `x - y`.
- **Errors:** `a - b` on a type with no instance says what `+` says today
  (`numbers.rs:833-836`): "on other types `-` is `Sub.sub`, and there's no `Sub` instance for
  `Grid` here". Prefix `-` on a type with `Sub` but no `Neg` names `Neg`.
- **`(-)`**, the bare operator (docs/syntax.md, "Operator sections"), follows: it's
  `a b => a - b` in a group.
- **The self-hosted formatter** (`tools/fmt`): no syntax changes, so nothing to do.
- **The kernel:** untouched; `docs/core.md` needs no change.

## 4. Where the instances and laws live

- **`Sub`, `Neg` and the `Nat`/`Int` instances** in std core, beside `Add`
  (`std/core/AddMul.sw`), so `-` is uniform as early as `+` is. `Nat.instSub` needs
  `Nat.addSub` (now in `std/Nat/Arith.sw:52`) and `Int`'s need `Int.addNeg`
  (`std/Int/Int.sw:164`) and a new `Int.addSub`; those move into core. If moving them drags
  too much with them, the instances can live later instead: on `Nat` and `Int` the operator
  builds the same term with or without the instance (`numbers.rs:2110-2122`), so only generic
  uses wait.
- **Generic lemmas** on the interfaces, in a new `std/Sub`: `Sub.subSelf`, `Sub.subZero`,
  `Sub.addSubLeft`, `Sub.addCancel`; `Neg.subEqAddNeg`, `Neg.subAdd` (`(x - y) + y = x`),
  `Neg.negNeg`, `Neg.negAdd`, `Neg.negZero`. A new instance gets them all for two proofs.
- **`Mod`:** `Mod.instSub` and `Mod.instNeg` from `Mod.sub`, `Mod.neg` and `Mod.addNeg`
  (`std/Mod/Mod.sw:91-124`), plus a new `Mod.addSub`. `Mod.sub` and `Mod.neg` stay as the
  named functions the instance's fields are.
- **`Coords`** (in `Aoc.Common`, the AoC session's): `Coords.instSub` with `sub =
  Coords.minus`, `Coords.instNeg` with `neg = Coords.negate`; both laws are `arithmetic` on
  each field.

## 5. Proof support

- **`arithmetic` and `algebra` are unaffected** on `Nat` and `Int`: they read the value, and
  the value is the same (`ring.rs:510-516`, `omega.rs:837, 858`). Existing lemmas and proofs
  read as they do now.
- **Inside a generic function**, `x - y` is `Sub.sub [sub := d] x y`, which the tactics treat
  as an atom, as they do `Add.add` with a local dictionary today. Proofs there use the
  generic lemmas of §4 by name.
- **Neither tactic works on `Mod` or `Coords` today** (both are `Nat`/`Int` only,
  `ring.rs:1-3`), and this design doesn't change that. An `algebra` for any `Neg` and `Mul`
  type is possible later (the laws are in the dictionaries) but is its own design.
- So the instances for `Int` and `Mod` need no extra lemmas *for the tactics*; they come
  with the generic lemmas for hand proofs.

## 6. Questions for Matt

- **D3883: should `-` on other types carry laws?** The problem: a `-` with no laws accepts
  any type but lets generic code prove nothing; a `-` with laws refuses types such as
  saturating counters. The change: `Sub` requires `(x + y) - y = x`, and `Neg` requires
  `x + (-x) = 0` (design C). What it does: `Nat`, `Int`, `Mod` and `Coords` all fit, and a
  generic proof can cancel. [rec: yes, lawful, as `Add` and `Mul` are; a type that breaks
  the law keeps a named function.]
- **D3884: the names `Sub` and `Neg`?** They sit beside `Add` and `Mul` and name the
  operation, as those do; the alternative is the algebra names (`AddGroup`), which say more
  but need the vocabulary. [rec: `Sub` and `Neg`.]
- **D3885: is prefix `-x` on other types part of this now?** It adds the `Neg` layer and
  one change to the group rules (§3.2). Without it `Coords` writes `Add.zero - step`, since
  `0` isn't a `Coords`. [rec: yes, in the same work, as its own stage.]

## 7. Calls I made

- `sub` is a field of `Sub`, never derived from `neg`, so that `Int`'s and `Nat`'s terms
  are unchanged (§2 B).
- `Neg`'s law is `addNeg`, with "`x - y = x + (-y)`" as a derived theorem, rather than the
  other way round: it is the more familiar statement and both `Int.addNeg` and `Mod.addNeg`
  exist already.
- `Neg` has `Sub` as its parent (a chain), rather than standing beside it: no diamonds.
- Homogeneous only (`a → a → a`); mixed-type subtraction stays out (§3.4).
- `/` and `%` stay numbers-only; `Float` and `with arithmetic` types keep their own `-`.
- Literals are unchanged; `Mod` literals are a follow-up, not part of this.
- No `Sub` or `Neg` instance for `Float` (it has no `Add`).
- Field and lemma names (`addSub`, `addNeg`, `Sub.subSelf`, …) are suggestions; the lane may
  adjust them to std's conventions.
- This reopens D166 ("no subtraction interface") and D315 (`Mod.sub` named, "no `Sub`
  interface for now"); both said "for now", and the ticket is the request to revisit.

## 8. Tickets to file

In order; each lane runs only the named tests.

| # | Stage | Model | Est. | Tests |
|---|---|---|---|---|
| 1 | `Sub` in std core with `Nat.instSub` and `Int.instSub` (moving `Nat.addSub`, adding `Int.addSub`); binary `-` through `Sub` in `numbers.rs` (§3.1); printer; the error note; `docs/syntax.md` "Numbers" and guide chapter 2. Standard brief lines for std core's native pins. | Opus (core language, D2506) | 45 min | the `-` cases added to `elaboration/operators.rs` (both ways, identical terms); one accept example (a user type with `-`) and one reject (no instance); `hash_stability` prelude snapshot unchanged |
| 2 | `Neg` with `Int.instNeg`; prefix `-` through `Neg` and the group rule (§3.2); printer; docs. | Opus | 30 min | new accept example (`-step`, `here + -step`), reject (`-x` with `Sub` but no `Neg`; `-n` on `Nat` unchanged); the negative-argument examples by name |
| 3 | Generic lemmas in `std/Sub` (§4); `Mod.instSub`, `Mod.instNeg`, `Mod.addSub`; restate `Mod`'s subtraction lemmas with `-`. | Sonnet | 30 min | `check --std` of `Mod/Mod.sw` and the new file; `Mod`'s existing tests by name |
| 4 | `Coords.instSub` and `Coords.instNeg` in `Aoc.Common`; day 3 uses `topRight - topLeft`. For the AoC session to adopt once 1 and 2 are merged, not a std lane. | AoC session | 15 min | check of `Aoc.Common.Plane` and 2026 day 3 |
| 5 | Design ticket: numerals at `Mod n` (`(1: Mod 6)` as `Mod.ofNat 1`), after the `Fin` literal rule (fin-literals.md), so `(next - prev - 1) + 1` reads as written. | Sonnet (short note) | 20 min | paper |

Stages 1 and 2 touch the same functions in `numbers.rs`, so they run one after the other; 3
can start once 1 is merged and picks up `Neg` after 2.

## 9. Not covered

- Whether `uniform_operators` (the option that sends `Nat`/`Int` operators through the
  dictionary always) is on anywhere but tests; I read only its use at `numbers.rs:2119`.
- The exact set of lemmas that must move into core for stage 1, and their knock-on in
  `core/order.txt`: read at file level only.
- `Bag`, `Map` and other std types that might want a `Sub` instance: not surveyed.
- A generic `algebra` over `Neg`/`Mul` types (§5).
