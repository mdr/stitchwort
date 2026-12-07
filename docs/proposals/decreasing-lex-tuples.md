# Proposal: `decreasing` with three or four parts (SW-6207)

Design note, 7 Dec 2026, for AoC 2026 day 7 part 2's constraint solver,
which wants `decreasing (unbounded, size, queue)`.

## How the pair is built

- **Statement.** `type Nat.LexLess a1 a2 b1 b2 = First (a1 < b1) | Second
  (a1 = b1) (a2 < b2)` in std core (`core/Division.sw`). A recursive call's
  obligation is `Nat.LexLess (m1 new) (m2 new) (m1 old) (m2 old)`.
- **Finding proofs.** `auto` (`auto.rs`, `lex_less`) and `arithmetic`
  (`omega.rs`, `lex_less`) try `First` from a proof of `a1 < b1`, then
  `Second` from `a1 = b1` (unified, or proved) and `a2 < b2`.
- **Compilation** (`decreasing.rs`): one fuel per part. `f.%go k1 k2 x… h1
  h2` takes both fuels' `Succ` cases, and `%rec y… p` decides `m1 y < m1
  x`: yes, the first fuel drops and the second restarts at `Succ (m2 y)`;
  no, the first fuel stays (`Nat.lexKeepsFirst`) and the second drops
  (`Nat.lexSecondLess`). `f.%irrel` and `f.unfold` follow the same
  decision with `Decidable.elimCong` / `Decidable.elimEq`. The kernel's
  size-change check accepts the fuels' lexicographic descent for any
  number of fuels.

## Options for longer tuples

**A. One relation per length, constructors per position.**
`Nat.LexLess3 a1 a2 a3 b1 b2 b3 = First (a1 < b1) | Second (a1 = b1) (a2 <
b2) | Third (a1 = b1) (a2 = b2) (a3 < b3)`, and `Nat.LexLess4` with
`Fourth`. "First two same, third drops" is `[decreasing :=
Nat.LexLess3.Third byComputing byComputing h]`. Auto tries each position in
turn, each earlier part's equality by unification or proof, as for the
pair. Compilation becomes a chain of decisions (part 1 dropped? else part
2? ...), each "no" passing on a shorter relation: per length two lemmas,
`Nat.lex3KeepsFirst` (the first stayed, so it's still under its fuel) and
`Nat.lex3Rest` (from `LexLess3` and the first not dropping, a `LexLess` of
the rest); the chain ends in the pair's own two lemmas. The pair's
generated terms, names and proofs are unchanged. The elaborator code is
general in the length; each further length is a std type, two lemmas and
three registry lines (about 20 lines). Cost: the generalisation of `go`,
`irrel` and `unfold` to a chain (estimated 300 lines changed), small
changes to auto, omega and the error message.

**B. One relation over a list.** `Nat.Lex (as bs: List Nat)` with `First (a
< b): Lex [a, ..as] [b, ..bs]` and `Next (a = b) (Lex as bs)`. Any length,
one type. But "third drops" is `Nat.Lex.Next byComputing (Nat.Lex.Next
byComputing (Nat.Lex.First h))`: a new proof style, not an extension of
the pair, whose `First`/`Second` would differ from it (or the pair moves to
it, breaking std and AoC proofs). The obligation also holds lists, so
`arithmetic` and auto must see through list literals, and needs an indexed
family or equation fields. Cost: higher than A, and the user-visible names
are new.

**C. Nested pairs over a pairing of Nats.** `(a, b, c)` as `(a, pair(b,
c))` with `pair` a Nat coding of `(b, c)`. Doesn't work: lexicographic
order on `(b, c)` with `c` unbounded has no order-preserving map into Nat
(ω² isn't below ω), so the second part couldn't be a `Nat`.

## Recommendation

**A, for three and four parts.** It is the pair's design extended plainly:
same constructor style (`First`, `Second`, `Third`, `Fourth`), same proof
style, the pair untouched (its terms and hashes don't move), and auto finds
guard-style proofs as it does for the pair. The elaborator handles any
length; four covers the solver's three with one to spare, and five or more
is a std-only addition if ever wanted. Longer tuples get an error naming
the limit. A general relation (B) would cost more and change how proofs
read.

Since A only adds names that extend the pair's, the lane implements it
without stopping (per the brief).
