-- A catch-all arm's facts reach a `match`, a local definition or a proof
-- written inside the arm (docs/proposals/catch-all-facts-in-helpers.md,
-- SW-7343, SW-7352). After `| 3 => …`, `n` is known not to be 3 only as a
-- mark on `n`; a `match` that isn't the arm's whole result, a local
-- definition and a tactic's proof become definitions of their own, whose
-- `n` is a plain parameter. When the kernel refuses one for that, it is
-- made again with the marks kept: a `match` or local definition takes the
-- facts as parameters, a proof stays where it was written.
import Std (Bool, Char, Nat, Text, auto)

def g (n: Nat): Nat := match n with
  | 3 => 0
  | _ => 1

def apart (n: Nat) [auto ok: n ≠ 3]: Nat := n

def needs (n: Nat) [auto ok: g n = 1]: Nat := n

def T (n: Nat): Type := match n with
  | 3 => Bool
  | _ => Nat

-- `match`es inside the arm.

def oneArm (c: Unit) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    (let p: n ≠ 3 := (match c with
       | Trivial => auto);
     1)

def nonTail (c: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    1
      + (match c with
        | True => (let p: n ≠ 3 := auto; 1)
        | False => 2)

def handTrick (c: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    1
      + (match c with
        | True =>
          (let p: n ≠ 3 := (h =>
             J
               (y q =>
                 match y with
                   | 3 => Void
                   | _ => Unit)
               Trivial
               h);
           1)
        | False => 2)

def letOutside (c: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    (let ne: n ≠ 3 := auto;
     let p: n ≠ 3 := (match c with
       | True => ne
       | False => auto);
     1)

def nested (c: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    (let p: g n = 1 := (match c with
       | True => byComputing
       | False => byComputing);
     1)

def natInner (c n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    (let p: n ≠ 3 := (match c with
       | 0 => auto
       | _ => auto);
     1)

def helperInHelper (c e: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    1
      + (match c with
        | True =>
          1
            + (match e with
              | True => (let p: n ≠ 3 := auto; 1)
              | False => 2)
        | False => 2)

-- A local definition inside the arm.

def localDef (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    def go (k: Nat): n ≠ 3 := auto
    let p: n ≠ 3 := go 0
    1

-- A local definition given the facts on one attempt and lifted again on
-- the next, when the `match` beside it needs them too.
def localGo (c: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    def go (k: Nat): Nat := apart n + k
    go 1
      + (match c with
        | True => apart n
        | False => 2)

-- Characters and texts: the marks are on the codes the split introduced.

def charOuter (c: Bool) (d: Char): Nat := match d with
  | 'k' => 0
  | _ =>
    (let p: d ≠ 'k' := (match c with
       | True => auto
       | False => auto);
     1)

def textOuter (c: Bool) (t: Text): Nat := match t with
  | "ab" => 0
  | _ =>
    (let p: t ≠ "ab" := (match c with
       | True => auto
       | False => auto);
     1)

-- Proofs inside the arm: a statement that needs the mark to be well-formed,
-- or one that holds only by computing with it.

def stmtCall (n: Nat): Nat := match n with
  | 3 => 0
  | _ => (let p: apart n + 0 = apart n := arithmetic; 1)

def typeNeeds (n: Nat) (x: T n): Nat := match n with
  | 3 => 0
  | _ => (let p: x + 0 = x := arithmetic; x)

def stmtTrue (n: Nat): Nat := match n with
  | 3 => 0
  | _ => (let p: g n + 0 = 1 := arithmetic; 1)

def autoArg (n: Nat): Nat := match n with
  | 3 => 0
  | _ => needs n

def namedArg (n: Nat): Nat := match n with
  | 3 => 0
  | _ => needs n [ok := byComputing]

def capturedLet (n: Nat): Nat := match n with
  | 3 => 0
  | _ => (let q: g n = 1 := byComputing; let p: g n + 0 = 1 := rewrite q; 1)

-- Both at once: a proof kept in place inside a `match` given the facts.

def proofInHelper (c: Bool) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    1
      + (match c with
        | True => (let p: g n + 0 = 1 := arithmetic; 1)
        | False => 2)

-- They still compute, at the literal and off it.

test "nonTail" := nonTail True 3 == 0 && nonTail True 4 == 2 && nonTail False 5 == 3

test "helperInHelper" := helperInHelper True True 3 == 0 && helperInHelper True True 7 == 3

test "proofInHelper" := proofInHelper True 3 == 0 && proofInHelper False 9 == 3
