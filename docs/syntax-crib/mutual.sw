namespace Probe

def isEven (n: Nat): Bool := match n with
  | 0 => True
  | Succ m => isOdd m

def isOdd (n: Nat): Bool := match n with
  | 0 => False
  | Succ m => isEven m
