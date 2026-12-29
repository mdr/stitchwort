-- expect-error: E-TYPE-MISMATCH
-- A bad value for a proof field that has a default is told that it needn't be
-- given; one for a proof field without a default, or for data, is not.
import Std (byDecision)

type Crate = {
  size: Nat := 1,
  ok: size = size := byComputing,
  small: size < 10
}

def nonsense: Nat := 3

def crate: Crate := { size = 8, ok = nonsense, small = byDecision }

def withoutDefault: Crate := { size = 8, small = nonsense }

def data: Crate := { size = "8" }
