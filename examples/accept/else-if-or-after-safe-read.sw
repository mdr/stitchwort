-- In a chain of else-ifs, a later `||` or `&&` test gives its branch the
-- fact it needs (`b < xs.length`) though an earlier test read the list
-- safely: that test's own bound is still to be proved when the later branch
-- is looked at, and a proof still to be found doesn't hide the facts.
import Std (List, Nat, Option)

def orAfterTest (xs: List Nat) (a b x: Nat): Nat :=
  if a >= xs.length then 0
  else if xs.getLt a == x then 0
  else if b >= xs.length || x == 3 then 0
  else xs.getLt b

def andAfterTest (xs: List Nat) (a b x: Nat): Nat :=
  if a >= xs.length then 0
  else if xs.getLt a == x then 0
  else if !(b < xs.length && x != 3) then 0
  else xs.getLt b

def threeDeep (xs: List Nat) (a b c x: Nat): Nat :=
  if a >= xs.length then 0
  else if xs.getLt a == x then 1
  else if b >= xs.length || x == 3 then 2
  else if xs.getLt b == x then 3
  else if c >= xs.length || x == 4 then 4
  else xs.getLt c

-- The read's own bound holds the earlier read, and so its proof.
def readOfRead (xs ys: List Nat) (a x: Nat): Nat :=
  if a >= xs.length then 0
  else if xs.getLt a >= ys.length || x == 3 then 0
  else ys.getLt (xs.getLt a)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def headed (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Headed :=
  { items = xs, first = first, isHead = isHead }

-- A later `match` whose arm wants the `match`'s own equation.
def matchAfterTest (xs: List Nat) (a x: Nat): Nat :=
  if a >= xs.length then 0
  else
    match h: xs.getLt a == x with
      | True => 0
      | False =>
        match xs.head with
          | None => 0
          | Some first => (headed xs first).first

test "else-if-or-after-safe-read: the or chain reads its element" := orAfterTest [5, 6, 7] 0 2 9 == 7

test "else-if-or-after-safe-read: the and chain reads its element" := andAfterTest [5, 6, 7] 0 1 9 == 6

test "else-if-or-after-safe-read: three deep reads its element" := threeDeep [5, 6, 7] 0 1 2 9 == 7

test "else-if-or-after-safe-read: a read of a read" := readOfRead [1, 0] [5, 6, 7] 0 9 == 6

test "else-if-or-after-safe-read: a match after a read" := matchAfterTest [5, 6, 7] 1 9 == 5
