-- Outside the home: the compiler computes the sealed check on a text written
-- here, and a text known only at run time is checked first.
namespace Uses
import Dates (Date, fine, problem)
import Std (Option, Text)

def christmas: Date := Date.of "2026-12-25"

def leapDay: Date := Date.checked "2028-02-29"

--| A date read at run time: the check's answer is the proof.
def read (text: Text): Option Date := if ok: problem text = None then Some (Date.of text) else None

theorem byHand: problem "2026-12-25" = None := byComputing

test "a date" := christmas.show == "25.12.2026"

test "a checked date" := leapDay.show == "29.2.2028"

test "a date read at run time" := (read "2026-13-01").isNone ∧ (read "2026-01-13").isSome
