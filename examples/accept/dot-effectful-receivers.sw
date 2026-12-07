-- A dot call that performs, on a receiver whose type is only known by
-- elaborating it, in a function that has the ability: the call is seen to
-- perform before the receiver is elaborated against its expected type.
import Std (Fail, IO, Nat)

type Count = | MkCount (n: Nat)

def Count.safe (c: Count): {Fail} Nat := match c.n with
  | Zero => Fail.fail "zero"
  | Succ m => m

-- The branches of an `if`.
def fromIf (flag: Bool) (m: Nat): {Fail} Nat := (if flag then MkCount m else MkCount 1).safe

-- The arms of a `match`.
def fromMatch (m: Nat): {Fail} Nat :=
  (match m with
    | Zero => MkCount 1
    | Succ k => MkCount k).safe

-- A call of a local definition.
def fromLocal (m: Nat): {Fail} Nat :=
  def build (k: Nat): Count := MkCount k
  (build m).safe

-- A `let` block: its body is read in the let's scope.
def fromLet (m: Nat): {Fail} Nat := (let x := MkCount m; x).safe

-- A name the let binds shadows a global of the same name (`total`, a Nat
-- here): the receiver is the let's `Count`, not the global.
def total: Nat := 7

def fromShadow (m: Nat): {Fail} Nat := (let total := MkCount m; total).safe

def main(): {IO, Fail} () := IO.print "${fromIf True 2} ${fromMatch 3} ${fromLocal 4} ${fromLet 5} ${fromShadow 6}"
