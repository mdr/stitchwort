-- A written `List.rangeFrom count start` is not flagged by `range`: `List.range
-- a b` is `List.rangeFrom (b - a) a`, so `start ..< start + count` is the same
-- term only for literal numbers, and no fix could write it. A hint with no
-- fix was only noise (SW-6833).
import Std (List, Nat)

def window (start count: Nat): List Nat := List.rangeFrom count start

def firstFive: List Nat := List.rangeFrom 5 0
