-- expect-error: E-LET-REFUTABLE
-- A handler clause answers every use of its operation, so its argument's
-- pattern has to match every value, as a `let`'s does.
ability Ask where
  ask: Nat → {Ask} Nat

def answers (prog: () → {Ask} Nat): Nat := handle prog() with
  | return x => x
  | Ask.ask 0, resume => resume 1
