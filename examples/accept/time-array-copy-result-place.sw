-- expect-warning: W-ARRAY-COPY
-- A result that holds an argument inside it (a record built around it, a
-- `Some`) or a part of one (`crate.sack`) says where it sits, so a caller
-- changing the array at a path into the result relies on the argument's
-- part that path names: the array itself, or the array at `.sack.items`.
-- A caller using that again pays the copy of that array, `size + 1`, and
-- one using another part pays nothing.
import Std (Array, Nat, Option)

def hundred: Array Nat := Array.replicate (count := 100) 0

type Bag = { items: Array Nat, count: Nat }

def wrap (a: Array Nat): Bag := { items = a, count = 0 }

def growWrapped (a: Array Nat): Nat := (wrap a).items.push 1 |> .size

theorem growWrappedInPlace ∀ (a: Array Nat): growWrapped.time a = 5 := byComputing

def keepWrapped (a: Array Nat): Nat := growWrapped a + a.size

theorem keepWrappedCopies: keepWrapped.time hundred = 109 := byComputing

def growLet (a: Array Nat): Nat :=
  let bag: Bag := { items = a, count = 0 }
  bag.items.push 1 |> .size

def keepLet (a: Array Nat): Nat := growLet a + a.size

theorem keepLetCopies: keepLet.time hundred = 108 := byComputing

type Crate = { bag: Bag, tag: Nat }

def bagOf (crate: Crate): Bag := crate.bag

def growCrate (crate: Crate): Nat := (bagOf crate).items.push 1 |> .size

def countCrate (crate: Crate): Nat := growCrate crate + crate.tag

theorem countCrateInPlace ∀ (a: Array Nat) (n: Nat): countCrate.time { bag = { items = a, count = n }, tag = n } = 9 :=
  byComputing

def keepCrate (crate: Crate): Nat := growCrate crate + crate.bag.items.size

theorem keepCrateCopies: keepCrate.time { bag = { items = hundred, count = 0 }, tag = 0 } = 112 := byComputing

def someOf (a: Array Nat): Option (Array Nat) := Some a

def growSome (a: Array Nat): Nat := match someOf a with
  | Some b => b.push 1 |> .size
  | None => 0

def keepSome (a: Array Nat): Nat := growSome a + a.size

theorem keepSomeCopies: keepSome.time hundred = 108 := byComputing
