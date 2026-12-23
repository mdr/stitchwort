/-! One loop written four ways: plain recursion with an accumulator, `StateM`,
`StateT` over `Except` (a check that never fails), and `for` with `let mut`.
`loop MODE N`; every mode prints the same number. -/

def modulus : Nat := 1000000007

def step (acc i : Nat) : Nat := (acc + i * i % 7) % modulus

def plain (i acc : Nat) : Nat → Nat
  | 0 => acc
  | rest + 1 => plain (i + 1) (step acc i) rest

def stateful (i : Nat) : Nat → StateM Nat Unit
  | 0 => pure ()
  | rest + 1 => do
    modify (fun acc => step acc i)
    stateful (i + 1) rest

def checked (i : Nat) : Nat → StateT Nat (Except String) Unit
  | 0 => pure ()
  | rest + 1 => do
    let acc ← get
    unless acc < modulus do throw "out of range"
    set (step acc i)
    checked (i + 1) rest

def mutable (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [0:n] do
    acc := step acc i
  return acc

def main (args : List String) : IO Unit := do
  match args with
  | [mode, text] =>
    let n := text.toNat!
    let answer ←
      if mode == "plain" then pure (plain 0 0 n)
      else if mode == "state" then pure ((stateful 0 n).run 0).snd
      else if mode == "mut" then pure (mutable n)
      else match (checked 0 n).run 0 with
        | .ok (_, acc) => pure acc
        | .error message => throw (IO.userError message)
    IO.println s!"{answer}"
  | _ => throw (IO.userError "usage: MODE N")
