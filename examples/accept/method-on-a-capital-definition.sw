-- A method called on a definition with a capital letter runs where it is
-- written, as on one with a small letter. A name that is declared, here
-- `Closed.sign`, is read first.
import Std (Fail)
import Std.Fail (fail)

type Shop = { name: Text }

def Shop.enter (shop: Shop): {Fail} Nat := fail "${shop.name} is shut"

def Shop.sign (shop: Shop): {Fail} Text := fail shop.name

def Closed: Shop := { name = "Closed" }

def Closed.sign: Text := "back at two"

def visit (): {Fail} Nat :=
  let _seen := Closed.enter
  5

test "the call runs" := Fail.toResult visit == Err "Closed is shut"

test "a declared name is read first" := Closed.sign == "back at two"

test "a field" := Closed.name == "Closed"

-- A definition that performs an ability itself runs before the call on it.
def Lost: {Fail} Shop := fail "no map"

def search (): {Fail} Nat :=
  let _seen := Lost.enter
  5

test "the definition runs first" := Fail.toResult search == Err "no map"
