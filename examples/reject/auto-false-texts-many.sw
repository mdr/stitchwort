-- expect-error: E-AUTO-FALSE
-- A long list of texts doesn't flood the message (SW-7997): the first
-- twelve are shown, one to a line, and the rest are counted.
namespace Probe
import Std (List, Nat, Text, byDecision)

def faults (rows: Nat): List Text := (0 ..< rows).map (row => "row ${row} has no owner")

type Checked = { rows: Nat, fits: faults rows = [] }

def all: Checked := { rows = 10000, fits = byDecision }
