-- Where the lint `constant-pattern` stays quiet: nothing here can be read as
-- a comparison with the constant.
import Std (Bool, Nat, Option)

def limit: Nat := 100

def double (n: Nat): Nat := n + n

type Room: Type = { limit: Nat, name: Nat }

-- The comparison itself.
def compared (n: Option Nat): Bool := match n with
  | Some m if m == limit => True
  | _ => False

-- A function's name.
def function (n: Option Nat): Nat := match n with
  | Some double => double
  | None => 0

-- A record's field.
def field (room: Room): Nat := match room with | { limit, .. } => limit

-- A part named by a `let` or a lambda.
def parts (p: (Nat, Nat)): Nat :=
  let (limit, other) := p
  limit + other

-- The whole pattern.
def whole (n: Nat): Nat := match n with | limit => limit

-- A proof.
theorem proof ∀ (n: Option Nat) (h: n ≠ None): n.isSome = True := match n with
  | Some limit => byComputing
  | None => (h byComputing).impossible

@[allow "constant-pattern"]
def allowed (n: Option Nat): Nat := match n with
  | Some limit => limit
  | None => 0
