-- Adds `Shape.area`, in a namespace `Draw` doesn't import.
namespace Area

import Shapes (Shape, Square, Strip)

def Shape.area (shape: Shape): Nat := match shape with
  | Square side => side * side
  | Strip width height => width * height
