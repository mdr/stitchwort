namespace Use

import Lib (..)
import Std.Map (..)

def helper (n: Nat): Nat := n + 2

def size (n: Nat): Nat := n

def total: Nat := helper 1 + size 2

test "own names" := total == 5
