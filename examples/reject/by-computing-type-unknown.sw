-- expect-error: E-TYPE-MISMATCH
-- Nothing says which equation `byComputing` is to prove.
namespace Example

def number: Nat :=
  let f := n => byComputing
  1

def typed: Nat :=
  let f: ∀ (n: Nat) => n + 0 = n := n => byComputing
  1
