-- expect-error: E-MUTUAL-CONSTRUCTOR
-- The same for types with parameters: `menu.title` reads a `Menu n`, which
-- isn't finished in `Item`'s fields (SW-7933).
import Std (List, Nat, Text)

type Menu (n: Nat) = { title: Text, items: List (Item n) }

type Item (n: Nat) =
  | Sub (menu: Menu n) (titled: menu.title = "x")
  | Sep
