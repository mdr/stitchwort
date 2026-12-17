-- A written `List.rangeFrom count start` whose count is not the end less the
-- start is not flagged by `range`: `start ..< start + count` is the same term
-- only for literal numbers, and no fix could write it. A hint with no fix was
-- only noise (SW-6833). `lint-range-from-count.sw` has the flagged shape.
import Std (List, Nat)

def window (start count: Nat): List Nat := List.rangeFrom count start

def firstFive: List Nat := List.rangeFrom 5 0
