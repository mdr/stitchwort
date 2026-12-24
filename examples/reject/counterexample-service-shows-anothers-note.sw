-- expect-error: E-REFL
-- A service whose types have no proof fields, so that notes can be
-- compared: the note shown is still taken from the service's answer, not
-- made and compared with it, and one stored note is enough (SW-7915).
import Std (Bool, Empty, List, Nat, Option, Result, State, Text)

type UserId = new Text

type Note = { owner: UserId, title: Text, minutes: Nat, pinned: Bool }

type World = { notes: List Note }

ability Notes where
  find: Nat → {Notes} Option Note

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

type NoteError = | NoSuchNote (id: Nat)

-- The bug: nothing checks that the note is the user's.
def showNote (user: UserId) (id: Nat): {Notes, Throw NoteError} Note :=
  let Some note := Notes.find id else throw (NoSuchNote id)
  note

def notesInMemory (prog: () → {Notes, State World | e} a): {State World | e} a :=
  handle prog() with
    | return result => result
    | Notes.find id, resume => resume ((State.get ()).notes.get id)

def shownTo (world: World) (user: UserId) (id: Nat): Result Note NoteError :=
  State.run world (() =>
    notesInMemory (() =>
      handle showNote user id with
        | return note => Ok note
        | Throw.raise error, _ => Err error))
    |> .snd

theorem showsOnlyYourOwn ∀ (world: World) (user: UserId) (id: Nat) (note: Note)
    (shown: shownTo world user id = Ok note):
    note.owner = user :=
  byComputing
