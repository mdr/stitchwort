-- expect-error: E-UNKNOWN-NAME
-- A capital starts a constructor's name, so `let T := …` is a constructor
-- pattern, and there's no constructor `T`: the error says to write `let t`.

def zero (b: Bool): Nat :=
  let T: Nat → Type := match
    | _ => Nat;
  let x: T 0 := 0;
  x
