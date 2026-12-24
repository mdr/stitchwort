-- expect-error: E-MUTUAL-CONSTRUCTOR
-- A field's type can't read a field of a record defined together with it:
-- until every type of the group is finished, a `Menu` has no fields (SW-7933).
-- The fact goes in a type declared after them: accept/group-field-read-after.sw.
import Std (List, Nat, Text)
import Std.List (length)

type Menu = { title: Text, items: List Item }

type Item =
  | Sub (menu: Menu) (full: 0 < length menu.items)
  | Sep
