-- expect-error: E-MUTUAL-CONSTRUCTOR
-- Nor updated, which reads its fields and builds another (SW-7933).
import Std (List, Text)

type Menu = { title: Text, items: List Item }

type Item =
  | Sub (menu: Menu) (named: menu = { menu | title = "a" })
  | Sep
