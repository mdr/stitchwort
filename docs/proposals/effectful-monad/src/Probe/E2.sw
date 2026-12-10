namespace Probe.E2

import Std (List, Option, Emit)
import Std.Effect (Effects)

--| One record: an effect-polymorphic `map`, with its laws stated at the
--| empty row only (design (a)).
type FunctorE (f: Type → Type): Type 1 = {
  map: [a b: Type] → [e: Effects] → f a → (a → {e} b) → {e} f b,
  mapId: ∀ [a: Type] (m: f a) => map m (x => x) = m,
  mapMap: ∀ [a b c: Type] (m: f a) (g: a → b) (h: b → c) => map (map m g) h = map m (x => h (g x))
}

def optionF: FunctorE (a => Option a) := {
  map = Option.map,
  mapId = match | None | Some _ => byComputing,
  mapMap = m g h => match m with | None | Some _ => byComputing
}

def listF: FunctorE (a => List a) := { map = List.map, mapId = List.mapId, mapMap = m g h => List.mapMap m h g }
