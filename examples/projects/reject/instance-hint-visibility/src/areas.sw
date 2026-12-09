-- A dictionary of the right type, in a namespace `Draw` can't see.
namespace Areas

import Shapes (Shape, Area)

def shapeArea: Area Shape := { area = shape => 4 }
