-- `NonEmptyList.singleton x` where nothing says a `NonEmptyList` is
-- expected: there `[x]` would build a `List`, so the lint stays quiet. Also a
-- user's own `singleton`, and a declaration that allows the lint.
import Std (List, Nat, NonEmptyList)

def inferred (n: Nat): Nat := (NonEmptyList.singleton n).length

def Mine.singleton (n: Nat): List Nat := [n]

def own (n: Nat): List Nat := Mine.singleton n

@[allow "nonempty-brackets"]
def allowed (n: Nat): NonEmptyList Nat := NonEmptyList.singleton n

-- A record whose tail is not a list literal, and a user's own record type.
def tailed (n: Nat) (rest: List Nat): NonEmptyList Nat := { head = n, tail = rest }

type Pair2 = { head: Nat, tail: List Nat }

def mine (n: Nat): Pair2 := { head = n, tail = [] }
