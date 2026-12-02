-- Inside an abstract type's home, a `def` sees through the home's earlier
-- functions, as a theorem does: `T.inDef` returns `h: a.n = b.n` as a
-- proof of `a.get = b.get`, which holds because `get` reads `n`.
namespace Sealed
import Std (Nat)

abstract type T = { n: Nat }

def T.get (t: T): Nat := t.n

def T.inDef (a b: T) (h: a.n = b.n): a.get = b.get := h

def T.withLemma (a: T): Nat := (let same: a.get = a.n := byComputing; a.n)

theorem T.inTheorem ∀ (a b: T) (h: a.n = b.n): a.get = b.get := h
