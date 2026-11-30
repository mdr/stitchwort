theorem bad ∀ (a: Nat):
    a = a -- note
      :=
  calc a
    _ = a

theorem alone ∀ (a: Nat):
    a = a -- note
      :=
  calc a
    _ = a

def f (a: Nat):
    Nat -- note
      :=
  calc a
    _ = a

theorem viaMatch ∀ (a: Nat):
    a = a -- note
      :=
  match a with | _ => rfl
