-- A comparison of numbers waits for an unknown, `3 <= _`, and calls around it
-- wait for the comparison: `one (one (one (one (3 <= _))))`. Once the unknown is
-- found, all of them compute, however many there are. With more than three they
-- stayed as they were, and `use` was refused, though `explicit` was accepted
-- (SW-8777).

def one (b: Bool): Bool := match b with
  | True => True
  | False => False

def beside (b: Bool) (n: Nat): (Nat, Bool) := (n, b)

theorem explicit ∀
    (law: ∀ (n: Nat) => beside (one (one (one (one (Std.Nat.leq 3 n))))) n = (n, True)):
    beside True 5 = (5, True) :=
  law 5

theorem use ∀
    (law: ∀ (n: Nat) => beside (one (one (one (one (Std.Nat.leq 3 n))))) n = (n, True)):
    beside True 5 = (5, True) :=
  law _

theorem twenty ∀
    (law: ∀ (n: Nat) => beside
      (one
        (one
          (one
            (one
              (one
                (one
                  (one
                    (one
                      (one (one (one (one (one (one (one (one (one (one (one (one (Std.Nat.leq 3 n)))))))))))))))))))))
      n
      = (n, True)):
    beside True 5 = (5, True) :=
  law _

theorem products ∀
    (law: ∀ (n: Nat) => beside (one (one (one (one (Std.Nat.leq (n * n * n * n * n) 40))))) n = (n, True)):
    beside True 2 = (2, True) :=
  law _
