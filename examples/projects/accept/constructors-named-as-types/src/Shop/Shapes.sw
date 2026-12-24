-- Constructors named as types of the same namespace that are declared
-- further on: where a type is written, the name means the type.
namespace Shop.Shapes

import Std (Nat)

type Shape = | Circle (circle: Circle) | Square (square: Square)

type Circle = { radius: Nat }

type Square = { side: Nat }

test "a constructor above the type it is named as" := Shape.Circle { radius = 1 } != Shape.Square { side = 1 }
