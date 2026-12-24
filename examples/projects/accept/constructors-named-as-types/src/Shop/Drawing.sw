-- Constructors named as types of another namespace, which are written in full:
-- importing one here would clash with the constructor (E-IMPORT-CLASH).
namespace Shop.Drawing

type Item =
  | Circle (circle: Shop.Shapes.Circle)
  | Shape (shape: Shop.Shapes.Shape)
  | Blank

def Item.radius: Item → Std.Nat
  | Item.Circle circle => circle.radius
  | Item.Shape (Shop.Shapes.Shape.Circle circle) => circle.radius
  | _ => 0

test "a constructor named as a type of another namespace" := (Item.Circle { radius = 2 }).radius == 2
test "and one that holds it" := (Item.Shape (Shop.Shapes.Shape.Circle { radius = 3 })).radius == 3
