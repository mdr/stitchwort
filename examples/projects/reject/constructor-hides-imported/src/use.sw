-- The imported `Cell`'s `None` hides the prelude's. The arm that writes it
-- comes first, so the error is at the arm that is right: the note is about
-- the other.
namespace N.Use

import N.Cells (Cell)

def get (o: Option Nat): Nat := match o with
  | None => 0
  | Some n => n

def only (o: Option Nat): Nat := match o with
  | None => 0
  | _ => 1
