-- expect-warning: L-SPLIT-TRANSACTION
-- A library of one's own says what its operations share, and gets the warning
-- `Sql` has: `@[shared.read …]`, `@[shared.write …]` and `@[shared.whole …]`
-- on the functions that read, write and make several of these one step.
import Std (IO, Nat)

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

--| Not: it answers `Shelf` itself and does only what `work` does besides, here
--| nothing, so it is a model.
def onModel (count: Nat) (work: () → {Shelf | e} a): {e} (Nat, a) :=
  let go: Nat → {e} (Nat, a) :=
    handle work() with
      | return result => now => (now, result)
      | Shelf.look _, resume => now => resume now now
      | Shelf.put after, resume => _ => resume () after
  go count

--| Not: what is stored on a model is stored nowhere else.
def played: Nat :=
  let (now, before) := onModel 1 looked
  (onModel now (() => stored (before + 1))).fst

--| This one can reach a real shelf, through `IO`.
def onDisk (work: () → {Shelf} a): {IO} a :=
  handle work() with
    | return result => result
    | Shelf.look _, resume =>
      match IO.readLine () with
        | Some line => resume line.length
        | None => resume 0
    | Shelf.put after, resume =>
      IO.print "${after}"
      resume ()

--| Reported.
def moreOnDisk (): {IO} () :=
  let before := onDisk looked
  onDisk (() => stored (before + 1))

--| Reported: the model's runner is given `IO` as well, which could be a shelf.
def playedInIo (): {IO} Nat :=
  let (now, before) := onModel 1 (() =>
    IO.print "looking"
    looked ())
  (onModel now (() => stored (before + 1))).fst

--| Reported: what is played looks at the model too, but what it answers rests
--| on the real shelf.
def moreThanPlayed (): {Shelf} () :=
  let before := looked ()
  stored (onModel 1 (() => looked () + before)).snd

--| Reported: the same, where what is played has a name.
def moreThanNamed (): {Shelf} () :=
  let before := looked ()
  let work: () → {Shelf} Nat := () => looked () + before
  stored (onModel 1 work).snd

--| Not: `work` looks only where it is played.
def playedByName (): {Shelf} () :=
  let work: () → {Shelf} Nat := () => looked () + 1
  stored (onModel 1 work).snd
