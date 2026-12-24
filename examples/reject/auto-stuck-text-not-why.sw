-- expect-error: E-AUTO-STUCK
-- A check given a text with a variable in it, and a number that isn't
-- known either (SW-7698): the check may be stuck on the number, as this
-- one is, so the message doesn't blame the text.
namespace Probe
import Std (Bool, Nat, Text)

--| Whether `limit` is high enough; the label isn't read.
def allowed (limit: Nat) (label: Text): Bool := limit > 3

def tag (limit: Nat) (label: Text) [auto ok: allowed limit label = True]: Text := label

def greeting (limit: Nat) (name: Text): Text := tag limit "hello ${name}"
