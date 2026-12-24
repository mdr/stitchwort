-- expect-error: E-TYPE-MISMATCH
-- Where abilities sort in a row, read off the message: a row prints in the
-- order it is kept in. An ability every one of whose operations returns a
-- type with no constructors can't be resumed, and sorts before the others
-- (docs/proposals/row-order-control-first.md; SW-8067): the library's
-- `Abort`, `Fail` and `Throw`, and here `Quit`, `QuitAlias` (an alias of
-- `Empty` computes to it) and `QuitOwn` (its own empty type). Not
-- `QuitHidden`: an opaque definition's body is `Empty` to nobody, its own
-- file included. Not `Odd Empty`: an ability sorts in one place whatever
-- its arguments. Not `Mixed`, one of whose operations resumes.
import Std (Abort, Empty, Fail, State, Throw)

def Never: Type := Empty

opaque def Hidden: Type := Empty

type Nothing: Type

ability Quit where
  quit: () → {Quit} Empty

ability QuitAlias where
  quit: () → {QuitAlias} Never

ability QuitHidden where
  quit: () → {QuitHidden} Hidden

ability QuitOwn where
  quit: () → {QuitOwn} Nothing

ability Odd (t: Type) where
  odd: () → {Odd t} t

ability Mixed where
  stop: () → {Mixed} Empty
  ask: () → {Mixed} Nat

def rows
    (performs: () → {State Nat, Quit, QuitAlias, QuitHidden, QuitOwn, Odd Empty, Mixed, Fail, Throw Text, Abort} ()):
    Nat :=
  performs
