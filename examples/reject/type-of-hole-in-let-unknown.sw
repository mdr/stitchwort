-- expect-error: E-TYPE-MISMATCH
-- Nothing says what `_` is, nor what type `f` gives, which could differ for
-- each `x`: the error says so, and not `_ 1`.
namespace Example

def number: Nat :=
  let f := x => _
  f 1

def typed: Nat :=
  let f: Nat → Nat := x => x
  f 1
