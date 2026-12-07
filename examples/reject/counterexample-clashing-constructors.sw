-- expect-error: E-REFL
-- The counterexample's first-difference line names `Option.Some`, as the
-- values above it do, since this file's own `Maybe` has a `Some` too.
type Maybe = | Some (n: Nat) | None

type Pr = | Pair (x: Maybe) (y: Option Nat)

def bump (p: Pr): Pr := match p with
  | Pair x (Option.Some a) => Pair x (Option.Some (a + 1))
  | Pair x Option.None => Pair x Option.None

theorem bumpKeeps ∀ (p: Pr): bump p = p := byComputing
