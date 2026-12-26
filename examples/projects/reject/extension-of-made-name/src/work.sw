-- An enumeration has `after`, and a record `ext`, by itself: neither is
-- written in the type's file, so the error says where it comes from.
namespace Work

import Desk (Point, Taking)

def Taking.after (taking: Taking): Taking := taking

def Point.ext (point: Point): Nat := point.x
