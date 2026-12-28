-- expect-error: E-ABILITY
-- A method called on a definition with a capital letter is run by the `let`,
-- in a function that may not perform `Fail`.
import Std (Fail)
import Std.Fail (fail)

type Shop = { name: Text }

def Shop.enter (shop: Shop): {Fail} Nat := fail "${shop.name} is shut"

def Closed: Shop := { name = "Closed" }

def visit (): Nat :=
  let _seen := Closed.enter
  5
