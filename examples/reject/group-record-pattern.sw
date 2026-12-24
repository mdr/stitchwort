-- expect-error: E-MUTUAL-CONSTRUCTOR
-- Nor matched with a record pattern (SW-7933).
import Std (List, Nat, Text)
import Std.List (length)

type Menu = { title: Text, items: List Item }

type Item =
  | Sub (menu: Menu) (full: 0 < (match menu with | { title, items } => length items))
  | Sep
