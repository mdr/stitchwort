import Std (auto, Fail, List, Option)

-- A plain `if` on a `Bool` test gives its branches the fact the test makes,
-- as far as `auto` can use it: `a == b` is `a = b` in the `then` branch and
-- `a ≠ b` in the `else` branch, and `a != b` is `a ≠ b` in the `then`
-- branch. A proof field
-- left out, an `[auto]` argument and the `auto` term all find it.

type Square = { side: Nat, odd: side % 2 = 1 }

def make (side: Nat): Option Square := if side % 2 == 1 then Some { side } else None

type Other = { n: Nat, other: n ≠ 3 }

def makeOther (n: Nat): Option Other := if n != 3 then Some { n } else None

def needsOdd (n: Nat) [auto odd: n % 2 = 1]: Nat := n / 2

def half (n: Nat): Nat := if n % 2 == 1 then needsOdd n else n / 2

def evenOrNot (n: Nat): Nat :=
  if n % 2 == 1 then 0
  else
    let even: n % 2 ≠ 1 := auto
    1

def thenTerm (n: Nat): Nat := if n % 2 == 1 then (let odd: n % 2 = 1 := auto; 1) else 0

def notEqual (n: Nat): Nat := if n != 3 then (let other: n ≠ 3 := auto; 1) else 0

-- A test of a user's own `@[reading]` is read the same way.
def isBig (n: Nat): Bool := 100 < n

@[reading]
theorem isBigReads ∀ (n: Nat): isBig n ↔ 100 < n := { forward = h => h, backward = h => h }

type Big = { n: Nat, big: 100 < n }

def big (n: Nat): Option Big := if isBig n then Some { n } else None

-- The fact of an outer `if` reaches an inner one's branch.
def nested (n m: Nat): Option Square := if n % 2 == 1 then (if m == 3 then Some { side = n } else None) else None

-- An `[auto]` argument inside a `Bool` `if` that wants an enclosing
-- unnamed `match`'s hidden equation, not the test's, still finds it.
type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def headed (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Headed :=
  { items = xs, first = first, isHead = isHead }

def headedIf (xs: List Nat): {Fail} Nat :=
  let Some first := xs.head else Fail.fail "empty"
  if first == 3 then (headed xs first).first else 0

test "make" := (make 3).isSome && !(make 4).isSome

test "half" := half 7 == 3
