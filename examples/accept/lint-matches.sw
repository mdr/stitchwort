-- expect-warning: L-MATCHES
-- A lambda that only matches on its parameter and whose last alternative is
-- `_ => False` is `matches | p`: the lint `matches` says so, and its fix
-- writes it, leaving out each `=> True` (the same term).
import Std (List, Nat, Bool)

type Scan = | Corrupted (illegal: Nat) | Incomplete (missing: Nat) | Fine

def corrupted (scans: List Scan): List Scan := scans.filter (scan =>
  match scan with
    | Corrupted _ => True
    | _ => False)

def bad (scans: List Scan): Bool := scans.any (scan =>
  match scan with
    | Corrupted n => n > 2
    | Incomplete _ => True
    | _ => False)
