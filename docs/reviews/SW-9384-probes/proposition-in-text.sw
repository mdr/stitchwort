-- `a == b` can be written in a text, `a < b` can't; `(a < b: Bool)` can.
namespace Probe

import Std (Bool, Nat, Text)

def same (a b: Nat): Text := "${a == b}"

def less (a b: Nat): Text := "${(a < b: Bool)}"

def refused (a b: Nat): Text := "${a < b}"
