-- Finding 7. A right side that asks `auto` for a proof, inside the brackets of
-- other `&&`s: its check doubles at each level.
import Std (Bool, Nat, Set)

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
