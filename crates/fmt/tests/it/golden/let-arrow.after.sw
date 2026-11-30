-- `let p <- e` (D3823): `<-` is printed glued, with a space before it and
-- the gap after it as written (as in `rewrite`); `←` stays as written (D1209).
def fire (gate: Gate) (wires: Wires): Option Nat :=
  let left <-wires.get gate.left
  let (a, b) ← wires.pair gate.right
  let right <-
    let x <- wires.get gate.right
    Some (x + a + b)
  Some (left + right)

def inline (o: Option Nat): Option Nat := (let x <- o; Some x)
