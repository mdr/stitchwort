-- A neighbour: a clause that calls `resume` itself has its law by computing.
ability Ask where
  ask: () → {Ask} Nat

def answer (prog: () → {Ask} Nat): Nat :=
  handle prog() with
    | return x => x
    | ask (), resume => resume 3

theorem law ∀ (rest: Nat → {Ask} Nat): answer (() => rest (Ask.ask ())) = answer (() => rest 3) := byComputing
