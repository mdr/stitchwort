-- A file `lint: exclude:` lists: its `match-some` isn't reported.
namespace Excluded

def evens (xs: List Nat): List Nat := xs.filterMap (x =>
  match x with
    | 0 => Some 0
    | 2 => Some 2
    | _ => None)
