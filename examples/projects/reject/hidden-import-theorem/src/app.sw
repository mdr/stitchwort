-- `helper` below wins over the one `Lib` brings, so `twice`, above it and
-- unchanged, calls it: the theorem is false, and its error says why
-- (SW-6327, D3671).
namespace App
import Lib (..)

def twice (n: Nat): Nat := helper n

theorem twiceTwo: twice 2 = 4 := byComputing

def helper (n: Nat): Nat := 0
