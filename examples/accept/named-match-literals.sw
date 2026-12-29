-- expect-warning: W-UNREACHABLE
-- The equation of a named `match` on a test of literals alone says what it
-- proves where it is used: in the `True` arm `h: 3 ≤ 5` tells `most` its
-- `k`, as it does under `if h: 3 ≤ 5` and over a variable (SW-7869).
import Std (Nat, Int, Bool, Fail)

def most [k: Nat] (n: Nat) (bounded: n ≤ k): Nat := k

def below [k: Nat] (n: Nat) (bounded: n < k): Nat := k

def mostInt [k: Int] (n: Int) (bounded: n ≤ k): Int := k

def ofLiterals: Nat := match h: 3 ≤ 5 with
  | True => most 3 h
  | False => 0

def ofTyped: Nat := match h: (3: Nat) ≤ 5 with
  | True => most 3 h
  | False => 0

def ofAscii: Nat := match h: 3 <= 5 with
  | True => most 3 h
  | False => 0

def ofStrict: Nat := match h: 3 < 5 with
  | True => below 3 h
  | False => 0

def ofInt: Int := match h: (3: Int) ≤ 5 with
  | True => mostInt 3 h
  | False => 0

def ofLocal: Nat :=
  let grams := 1200
  match h: grams ≤ 30000 with
    | True => most grams h
    | False => 0

def ofParameter (n: Nat): Nat := match h: n ≤ 5 with
  | True => most n h
  | False => 0

-- The equation is used in both arms.
def refuted (n: Nat) (over: (n ≤ 5) = False): Nat := n

def ofBoth: Nat := match h: (7: Nat) ≤ 5 with
  | True => most 7 h
  | False => refuted 7 h

-- Where the block performs something.
def ofPerformed (weigh: Nat → {Fail} Nat): {Fail} Nat :=
  let more := weigh 3
  match h: 3 ≤ 5 with
    | True => most 3 h + more
    | False => weigh 0

-- Where a use says what the literals are, they are that.
def atMostFive (n: Int) (bounded: n ≤ 5): Int := n

def laterInt: Int := match h: 3 ≤ 5 with
  | True => atMostFive 3 h
  | False => 0

test "the bound found is the one written" :=
  ofLiterals == 5 && ofTyped == 5 && ofAscii == 5 && ofStrict == 5 && ofInt == 5 && ofLocal == 30000

test "both arms" := ofBoth == 7 && ofParameter 3 == 5 && ofParameter 9 == 0
