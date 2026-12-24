--| Remembering a function's answers: tabulate `f` once over the keys that
--| will be asked for, then read the table. Each function is proved equal to
--| the `f` it wraps, so a lemma about `f` carries over with one `rewrite`.
-- A file of its own, after `Function.sw`, so programs that never memoise
-- don't check `Map` and `Array` lemmas for it (docs/proposals/memoise.md).

import Std (Function)

--| `f`, with its answers on `keys` worked out once, now, and kept in a table
--| that the returned function reads. A key outside `keys` calls `f`, so the
--| result is `f` for every argument (`Function.memoiseOnIs`), only faster on
--| the keys listed.
--|
--| **Apply it once and keep the function**: the table belongs to the
--| function value. `memoiseOn keys f` bound to a name, passed to a loop or
--| stored in a record builds the table once; `Function.memoiseOn keys f x`
--| written fully applied where it runs again rebuilds the table on every
--| call, and is slower than no memo at all (10 times slower in a
--| measurement: 89.9 s against 8.29 s for 2,000 calls of a 20,000-step `f`).
--|
--| The table is a `Map`, so a read costs `O(log n)` for `n` keys; for the
--| keys `0 ..< n` of a `Nat` function, [`Function.memoiseBelow`] reads in
--| `O(1)`. The results are shared with the table, so a later in-place update
--| of one copies it.
--|
--| ```
--| import Std (Function)
--|
--| def squareOf: Nat → Nat := Function.memoiseOn [1, 2, 3].toSet (n => n * n)
--| -- squareOf 3 = 9, and squareOf 10 = 100 (10 is not a key, so `f` runs)
--| ```
@[noReceiver]
def Function.memoiseOn [auto ord: Ord k] (keys: Set k) (f: k → v): k → v :=
  let table := Map.fromKeys keys f
  key =>
    match table.get key with
      | Some value => value
      | None => f key

--| `Function.memoiseOn keys f` agrees with `f` at every key: on a listed one
--| it reads the table, which holds `f key`; on any other it is `f key`.
theorem Function.memoiseOnIs ∀ [auto ord: Ord k] (keys: Set k) (f: k → v) (key: k):
    Function.memoiseOn keys f key = f key :=
  rewrite Map.getFromKeys keys f key then match c: key ∈ keys with | True | False => byComputing

--| `Function.memoiseOn keys f` is `f`: rewrite with this once and a proof is
--| about `f` again.
theorem Function.memoiseOnSame ∀ [auto ord: Ord k] (keys: Set k) (f: k → v): Function.memoiseOn keys f = f :=
  Function.ext (Function.memoiseOnIs keys f)

--| `f`, with its answers on every value of a finite type worked out once and
--| kept, as [`Function.memoiseOn`] does for a list of keys (`Finite.all`
--| lists them). Apply it once and keep the function; see `memoiseOn`.
--|
--| ```
--| import Std (Function)
--|
--| def negated: Bool → Bool := Function.memoise (b => !b)
--| -- negated True = False
--| ```
def Function.memoise [auto fin: Finite k] [auto ord: Ord k] (f: k → v): k → v := Function.memoiseOn Finite.all.toSet f

--| `Function.memoise f` is `f`.
theorem Function.memoiseSame ∀ [auto fin: Finite k] [auto ord: Ord k] (f: k → v): Function.memoise f = f :=
  Function.memoiseOnSame Finite.all.toSet f

--| A `Nat` function with its answers below `n` worked out once, in an
--| [`Array`], so a read below `n` takes `O(1)`; at or above `n` it calls
--| `f`. Apply it once and keep the function; see [`Function.memoiseOn`].
--|
--| ```
--| import Std (Function)
--|
--| def triangle: Nat → Nat := Function.memoiseBelow 100 (n => n * (n + 1) / 2)
--| -- triangle 4 = 10, and triangle 200 = 20100 (past the table, `f` runs)
--| ```
@[noReceiver]
def Function.memoiseBelow (n: Nat) (f: Nat → v): Nat → v :=
  let table := Array.tabulate n f
  index =>
    match table.get index with
      | Some value => value
      | None => f index

--| `Function.memoiseBelow n f` agrees with `f` at every index.
theorem Function.memoiseBelowIs ∀ (n: Nat) (f: Nat → v) (index: Nat): Function.memoiseBelow n f index = f index :=
  rewrite List.getMapRangeFrom f n 0 index then match c: index < n with | True | False => byComputing

--| `Function.memoiseBelow n f` is `f`.
theorem Function.memoiseBelowSame ∀ (n: Nat) (f: Nat → v): Function.memoiseBelow n f = f :=
  Function.ext (Function.memoiseBelowIs n f)

test "memoiseOn: keys and other arguments" :=
  let squares: Nat → Nat := Function.memoiseOn [1, 2, 3].toSet (n => n * n)
  squares 3 == 9 ∧ squares 10 == 100 ∧ squares 0 == 0
test "memoise: every value of a finite type" :=
  let negated: Bool → Bool := Function.memoise (b => !b)
  negated True == False ∧ negated False == True
test "memoiseBelow: inside and past the table" :=
  let triangle: Nat → Nat := Function.memoiseBelow 100 (n => n * (n + 1) / 2)
  triangle 4 == 10 ∧ triangle 99 == 4950 ∧ triangle 200 == 20100
test "memoiseBelow: empty table" :=
  let plain: Nat → Nat := Function.memoiseBelow 0 (n => n + 1)
  plain 5 == 6
