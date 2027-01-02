--| One wrong step at the end (`quiet.right.left`, a field too many): 7 s to say so.
import Std (List, Map, Option, Text)

type Reason = | Missing | Older (need: Text) | Rebuilt (need: Text)

def newer (stamps: Map Text Nat) (made: Nat) (need: Text): Bool := match stamps.get need with
  | Some changed => made < changed
  | None => False

def reasonFor (stamps: Map Text Nat) (stale: Map Text Reason) (needs: List Text) (name: Text): Option Reason :=
  match stamps.get name with
    | None => Some Missing
    | Some made =>
      match needs.find (need => need ∈ stale || need ∉ stamps) with
        | Some need => Some (Rebuilt need)
        | None => needs.find (newer stamps made) |> .map Older

theorem allExist ∀ (stamps: Map Text Nat) (stale: Map Text Reason) (needs: List Text) (name need x0 x1 x2 x3 x4: Text)
    (none: reasonFor stamps stale needs name = None)
    (listed: need ∈ needs):
    stamps.get need ≠ None :=
  absent =>
    if p0: x0 ∈ stale then ?
    if p1: x1 ∈ stale then ?
    if p2: x2 ∈ stale then ?
    if p3: x3 ∈ stale then ?
    if p4: x4 ∈ stale then ?
    match made: stamps.get name with
      | Some time =>
        match first: needs.find (need => need ∈ stale || need ∉ stamps) with
          | None =>
            match second: needs.find (newer stamps time) with
              | None =>
                let quiet := List.findNoneFails _ _ first need listed
                rewrite absent at quiet then (match quiet.right.left with | ())
