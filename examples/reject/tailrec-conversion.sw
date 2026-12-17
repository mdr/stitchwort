-- expect-error: E-TAILREC
-- A row-polymorphic function calling itself in the body of a handler that
-- adds ability `B`: the self-call's row `{A | e}` is converted into the
-- handler body's row `{A, B | e}` with a conversion (`translateD`), which
-- runs after the call returns.
import Std (Nat)

ability A where
  a: () → {A} Nat

ability B where
  b: () → {B} ()

@[tailrec]
def loop (n: Nat): {A | e} Nat := match n with
  | 0 => 0
  | Succ k =>
    handle loop k with
      | return x => x
      | B.b u, next => next ()
