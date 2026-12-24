-- A `match` in a statement whose first arm could be a `Bool`, and a later
-- one can only be a proposition: every arm is a proposition.
namespace Probe

theorem anyLater ∀ (n: Nat):
    match n with
      | 0 => n = n ∧ 1 = 1
      | Succ k => ∀ (j: Nat) => j = j :=
  match n with
    | 0 => Both byComputing byComputing
    | Succ k => j => byComputing

theorem functionsLater ∀ (n: Nat):
    match n with
      | 0 => n = n ∧ 1 = 1
      | Succ k => (j => j + k) = ((j: Nat) => j + k) :=
  match n with
    | 0 => Both byComputing byComputing
    | Succ k => byComputing

-- Said outright, whatever the arms could be.
theorem said ∀ (n: Nat):
    (match n with
      | 0 => n = n ∧ 1 = 1
      | Succ k => n = n: Prop) :=
  match n with
    | 0 => Both byComputing byComputing
    | Succ k => byComputing
