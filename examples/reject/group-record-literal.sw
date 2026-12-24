-- expect-error: E-MUTUAL-CONSTRUCTOR
-- A record of the group can't be built in the group's fields: a literal is
-- its constructor, which doesn't exist yet (SW-7933).
import Std (List, Text)

type Menu = { title: Text, items: List Item }

type Item =
  | Sub (menu: Menu) (empty: menu = { title = "a", items = [] })
  | Sep
