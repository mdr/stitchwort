-- expect-warning: L-SPLIT-TRANSACTION
-- A library of one's own says what its operations share, and gets the warning
-- `Sql` has: `@[shared.read …]`, `@[shared.write …]` and `@[shared.whole …]`
-- on the functions that read, write and make several of these one step.
import Std (Nat)

ability Shelf where
  look: () → {Shelf} Nat
  put: Nat → {Shelf} ()

@[shared.read "the shelf"]
def looked (): {Shelf} Nat := Shelf.look ()

@[shared.write "the shelf"]
def stored (count: Nat): {Shelf} () := Shelf.put count

@[shared.whole "the shelf"]
def alone (work: () → {Shelf} a): {Shelf} a := work ()

--| Reported.
def more (): {Shelf} () := stored (looked () + 1)

--| Not: one step.
def moreAlone (): {Shelf} () := alone (() => stored (looked () + 1))

--| Not: what is stored is the same whatever was read.
def fresh (): {Shelf} Nat :=
  let before := looked ()
  stored 0
  before
