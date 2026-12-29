-- None of these hides a local of the same definition: `_`, which binds
-- nothing, the same name in each alternative of an or-pattern, siblings that
-- each bind a name once, a name that is a top-level definition (that is
-- `W-LAMBDA-SHADOW`'s), a constructor in a pattern, a later binder after the
-- first one's scope has ended, a declaration that allows the lint, a `match`
-- arm that rebinds the name of the variable it matches (also as the receiver
-- of a dot call, and per scrutinee), and a bind or a callback that names what
-- is made of the old value.
import Std (Bool, Char, List, Nat, Option, Result, Set, Text)

def count (xs: List Nat): Nat := xs.length

def underscores (xs: List Nat): List Nat := xs.map (_ => 1) |> .map (_ => 2)

def alternatives (o: Option (Nat, Nat)): Nat := match o with
  | Some (n, 0) | Some (0, n) => n
  | _ => 0

def siblings (xs: List Nat): List Nat := xs.map (x => x + 1) ++ xs.map (x => x * 2)

def toplevel (xs: List Nat): List Nat := xs.map (count => count + 1)

def constructors (o: Option Nat): Nat := match o with
  | Some n => n
  | None => 0

def after (n: Nat): Nat :=
  let a := n + 1
  a * [1, 2].length

def twoArms (o p: Option Nat): Nat := match o with
  | Some x => x
  | None =>
    match p with
      | Some x => x
      | None => 0

def predecessor (k: Nat): Nat := match k with
  | Succ k => k
  | 0 => 0

def tail (xs: List Nat): Nat := match xs with
  | [x, ..xs] => x + xs.length
  | [] => 0

def paren (c: Char): Bool := match c with
  | c if c == '(' => True
  | _ => False

def seenNew (seen: Set Nat) (x: Nat): Nat := match seen.insertNew x with
  | Some seen => seen.size
  | None => 0

def pairs (a b: Option Nat): Nat := match a, b with
  | Some a, Some b => a + b
  | _, _ => 0

@[allow "shadow"]
def allowed (n: Nat): List Nat := [1, 2].map (n => n + 1)

-- What the matched call leaves of a variable it is given takes its name.
def next (count: Nat) (rest: List Nat): Option (Nat, List Nat) := match rest with
  | [x, ..rest] => Some (x + count, rest)
  | [] => None

def firstTwo (rest: List Nat): Nat := match next 0 rest with
  | Some (x, rest) => x + rest.length
  | None => 0

-- A bind, and a function given to a call, may give the name back to what is
-- made of the old value: the call's receiver or an earlier argument uses it.
def checked (name text: Text): Result Text Text := if text.isEmpty then Err "${name} is empty" else Ok text

def address (host port: Text): Result (Text, Text) Text :=
  let host <- checked "HOST" host
  let port <- checked "PORT" port
  Ok (host, port)

def firstTwoBound (rest: List Nat): Option Nat :=
  let (x, rest) <- next 0 rest
  let (y, rest) <- next x rest
  Some (y + rest.length)

def called (host port: Text): Result Text Text :=
  (checked "HOST" host).flatMap (host => (checked "PORT" port).map (port => host ++ port))

def told (why: Option Text): Text := (why.map (why => "${why}: ${why}")).getOr ""

def piped (total: Nat) (rows: List (List Nat)): Nat :=
  rows.foldLeft total (total row => row.foldLeft total (total n => total + n * total))

def fed (rest: List Nat): Nat := next 0 rest |> .map (match | (x, rest) => x + rest.length) |> .getOr 0
