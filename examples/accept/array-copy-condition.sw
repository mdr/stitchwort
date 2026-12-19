-- A change to one field of an unshared record in an `if`'s condition, with
-- another field read in a branch: in place. The runtime takes the record
-- apart before the `if`, so nothing else holds the changed array while the
-- condition runs (SW-7286; crates/rt/src/opt.rs, `Simp::take_apart`).
-- `crates/rt/tests/it/arrays.rs` checks the machine copies nothing here.
import Std (Array, Nat)

type Duo = { left: Array Nat, right: Array Nat }

type Boxed = { inner: Duo, tag: Nat }

def condFlat (duo: Duo): Nat := if (duo.left.push 1).size > 3 then duo.right.size else 0

-- The other field read in both branches, and in the condition after the
-- change.
def condBoth (duo: Duo): Nat := if (duo.left.push 1).size > duo.right.size then duo.right.size + 1 else duo.right.size

-- The same one record deeper, and through a `let` alias of the inner record.
def condNested (b: Boxed): Nat := if (b.inner.left.push 1).size > 3 then b.inner.right.size else 0

def condAlias (b: Boxed): Nat :=
  let r := b.inner
  if (b.inner.left.push 1).size > 3 then r.right.size else 0

def hundred: Array Nat := Array.replicate (count := 100) 0

def boxedHundred: Boxed := { inner = { left = hundred, right = hundred }, tag = 3 }

def main(): {IO} () :=
  let flat: Duo := { left = Array.replicate 4 0, right = Array.replicate 2 1 }
  let both: Duo := { left = Array.replicate 4 0, right = Array.replicate 2 1 }
  let nested: Boxed := { inner = { left = Array.replicate 4 0, right = Array.replicate 2 1 }, tag = 3 }
  let aliased: Boxed := { inner = { left = Array.replicate 4 0, right = Array.replicate 2 1 }, tag = 3 }
  IO.print (if condFlat flat + condBoth both + condNested nested + condAlias aliased = 9 then "ok" else "wrong")

-- A copy would add `size + 1`, 101.
theorem condFlatInPlace: condFlat.time { left = hundred, right = hundred } = 7 := byComputing

theorem condBothInPlace: condBoth.time { left = hundred, right = hundred } = 10 := byComputing

theorem condNestedInPlace: condNested.time boxedHundred = 9 := byComputing

theorem condAliasInPlace: condAlias.time boxedHundred = 9 := byComputing
