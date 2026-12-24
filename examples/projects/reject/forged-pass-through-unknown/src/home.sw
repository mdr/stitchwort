-- A pass nobody outside may make, and a lemma whose statement shows how it is made.
namespace Home
import Std (Nat)

abstract type Pass = | Token

def Pass.use (pass: Pass) (n: Nat): Nat := n

theorem Pass.shown: Pass.use Token 0 = Pass.use Token 0 := byComputing
