-- expect-error: E-RECORD-FIELD
-- A chain of `else if`s whose last branch's proof field no test gives: the
-- retry with each test's fact costs a few checks per level, not two to the
-- power of the chain's depth (this one took minutes that way).

type Third = { n: Nat, third: n % 3 = 1 }

def chain (n: Nat): Option Third :=
  if n == 100 then None
  else if n == 101 then None
  else if n == 102 then None
  else if n == 103 then None
  else if n == 104 then None
  else if n == 105 then None
  else if n == 106 then None
  else if n == 107 then None
  else if n == 108 then None
  else if n == 109 then None
  else if n == 110 then None
  else if n == 111 then None
  else if n == 112 then None
  else if n == 113 then None
  else if n == 114 then None
  else if n == 115 then None
  else if n == 116 then None
  else if n == 117 then None
  else if n == 118 then None
  else if n == 119 then None
  else if n % 2 == 1 then Some { n }
  else None
