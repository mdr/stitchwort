-- expect-error: E-ABILITY
-- Nothing is thrown in `body`, so nothing says what `Throw` holds: the note
-- names the two ways on. Where something is thrown, it names its type.

import Std (Fail, Nat, Text, Throw)

def tried (body: () → {Fail, Throw r} Nat): {Fail, Throw r} Nat := body ()

def count (): {Fail} Nat := tried (() => 3)

def refused (): {Fail} Nat := tried (() => Throw.throw "closed")
