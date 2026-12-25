import Std (Bool, List, Nat, Set)
def right4 (n: Nat) (xs: List Nat) (s: Set Nat) (h: n < xs.length): Bool :=
  n + 0 ∈ s && (n + 1 ∈ s && (n + 2 ∈ s && (n + 3 ∈ s && (xs.getLt n == 3))))
def right8 (n: Nat) (xs: List Nat) (s: Set Nat) (h: n < xs.length): Bool :=
  n + 0 ∈ s
    && (n + 1 ∈ s
      && (n + 2 ∈ s && (n + 3 ∈ s && (n + 4 ∈ s && (n + 5 ∈ s && (n + 6 ∈ s && (n + 7 ∈ s && (xs.getLt n == 3))))))))
def right12 (n: Nat) (xs: List Nat) (s: Set Nat) (h: n < xs.length): Bool :=
  n + 0 ∈ s
    && (n + 1 ∈ s
      && (n + 2 ∈ s
        && (n + 3 ∈ s
          && (n + 4 ∈ s
            && (n + 5 ∈ s
              && (n + 6 ∈ s
                && (n + 7 ∈ s && (n + 8 ∈ s && (n + 9 ∈ s && (n + 10 ∈ s && (n + 11 ∈ s && (xs.getLt n == 3))))))))))))
def lam3 (xs: List Nat) (s: Set Nat): Bool :=
  (xs.any (x0 => x0 ∈ s && (xs.any (x1 => x1 ∈ s && (xs.any (x2 => x2 ∈ s && x0 < 5))))))
def lam6 (xs: List Nat) (s: Set Nat): Bool :=
  (xs.any (x0 =>
    x0 ∈ s
      && (xs.any (x1 =>
        x1 ∈ s
          && (xs.any (x2 =>
            x2 ∈ s && (xs.any (x3 => x3 ∈ s && (xs.any (x4 => x4 ∈ s && (xs.any (x5 => x5 ∈ s && x0 < 5))))))))))))
def lam9 (xs: List Nat) (s: Set Nat): Bool :=
  (xs.any (x0 =>
    x0 ∈ s
      && (xs.any (x1 =>
        x1 ∈ s
          && (xs.any (x2 =>
            x2 ∈ s
              && (xs.any (x3 =>
                x3 ∈ s
                  && (xs.any (x4 =>
                    x4 ∈ s
                      && (xs.any (x5 =>
                        x5 ∈ s
                          && (xs.any (x6 =>
                            x6 ∈ s && (xs.any (x7 => x7 ∈ s && (xs.any (x8 => x8 ∈ s && x0 < 5))))))))))))))))))
def ok (n: Nat) (s: Set Nat) [auto h: n ∈ s]: Bool := n != 3
def need4 (n: Nat) (s: Set Nat) (k: n ∈ s): Bool := n + 0 ∈ s && (n + 1 ∈ s && (n + 2 ∈ s && (n + 3 ∈ s && (ok n s))))
def need8 (n: Nat) (s: Set Nat) (k: n ∈ s): Bool :=
  n + 0 ∈ s
    && (n + 1 ∈ s && (n + 2 ∈ s && (n + 3 ∈ s && (n + 4 ∈ s && (n + 5 ∈ s && (n + 6 ∈ s && (n + 7 ∈ s && (ok n s))))))))
def need12 (n: Nat) (s: Set Nat) (k: n ∈ s): Bool :=
  n + 0 ∈ s
    && (n + 1 ∈ s
      && (n + 2 ∈ s
        && (n + 3 ∈ s
          && (n + 4 ∈ s
            && (n + 5 ∈ s
              && (n + 6 ∈ s
                && (n + 7 ∈ s && (n + 8 ∈ s && (n + 9 ∈ s && (n + 10 ∈ s && (n + 11 ∈ s && (ok n s))))))))))))
def need14 (n: Nat) (s: Set Nat) (k: n ∈ s): Bool :=
  n + 0 ∈ s
    && (n + 1 ∈ s
      && (n + 2 ∈ s
        && (n + 3 ∈ s
          && (n + 4 ∈ s
            && (n + 5 ∈ s
              && (n + 6 ∈ s
                && (n + 7 ∈ s
                  && (n + 8 ∈ s
                    && (n + 9 ∈ s && (n + 10 ∈ s && (n + 11 ∈ s && (n + 12 ∈ s && (n + 13 ∈ s && (ok n s))))))))))))))
