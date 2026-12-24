-- expect-error: E-TUPLE-PARTS
-- The statements of a list of proofs are too long to show whole, and are
-- alike but for the crate each is about: that is what is shown, not the hold
-- they share.
import Std (byDecision, List, Nat, Text)

type Hold = { ship: Text, width: Nat, height: Nat, depth: Nat, doors: List Text, refrigerated: List Text }

type Crate = { label: Text, width: Nat }

def Hold.takes (hold: Hold) (crate: Crate): Bool := crate.width < hold.width

def crates: List Crate := [
  { label = "apples", width = 90 },
  { label = "pears", width = 120 },
  { label = "timber", width = 230 }
]

theorem allFit: List.All (crate => Hold.takes { ship = "Curlew", width = 240, height = 260, depth = 1200, doors = ["fore", "aft", "starboard side", "port side"], refrigerated = ["fore lower deck", "aft lower deck"] } crate) crates :=
  (byDecision, byDecision, ())
