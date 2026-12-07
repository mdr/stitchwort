# L-WALK-UNUSED: An item of a `walk` that no step uses

A warning: a `walk` list names a function whose arm equations no step of the proof uses, so walking it only costs time. Remove it from the list. There is no fix: the list is written by hand, and taking an item out is the author's call.

```sw broken
import Std (Parse, Option, Nat)

def look(): {Parse Nat} Option Nat := Parse.next (n => True)

@[walk]
theorem givesLook: Parse.Gives Parse.Invariant.any (() => look()) ((v: Option Nat) => True) :=
  Parse.readsWeaken (Parse.readsNext (n => True)) (read value proved => byComputing)

theorem oneEqOne: 1 = 1 := byComputing

def once(): {Parse Nat} Option Nat := look()

theorem givesOnce: Parse.Gives Parse.Invariant.any (() => once()) ((v: Option Nat) => True) :=
  byWalking [givesLook, oneEqOne]
```

```sw fixed
import Std (Parse, Option, Nat)

def look(): {Parse Nat} Option Nat := Parse.next (n => True)

@[walk]
theorem givesLook: Parse.Gives Parse.Invariant.any (() => look()) ((v: Option Nat) => True) :=
  Parse.readsWeaken (Parse.readsNext (n => True)) (read value proved => byComputing)

def once(): {Parse Nat} Option Nat := look()

theorem givesOnce: Parse.Gives Parse.Invariant.any (() => once()) ((v: Option Nat) => True) :=
  byWalking [givesLook]
```
