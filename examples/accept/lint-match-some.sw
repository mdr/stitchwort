-- expect-warning: L-MATCH-SOME
-- A lambda that only matches on its parameter, whose results are `Some e`
-- and whose last alternative is `_ => None`, is `match some | p => e`: the
-- lint `match-some` says so, and its fix writes it (the same term, so
-- every hash is kept). On two parameters, the clause lambda takes two
-- patterns an alternative.
import Std (List, Nat, Option, Map)

type Scan = | Corrupted (illegal: Nat) | Incomplete (missing: Nat) | Fine

def illegals (scans: List Scan): List Nat := scans.filterMap (scan =>
  match scan with
    | Corrupted illegal => Some illegal
    | _ => None)

def firstMissing (scans: List Scan): Option Nat := scans.findMap (scan =>
  match scan with
    | Incomplete missing => Some missing
    | _ => None)

def keepOdd (m: Map Nat Nat): Map Nat Nat := m.filterMap (k v =>
  match k, v with
    | 1, n => Some n
    | 3, n => Some (n + 1)
    | _, _ => None)
