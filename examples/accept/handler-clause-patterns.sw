-- A handler clause's argument may be any pattern that matches every value
-- (docs/proposals/handler-clause-patterns.md): `| op p, k => body` is
-- `| op x, k => body` with `let p := x` as the body's first line. Each
-- `…ByHand` is written that way, and the test
-- `handler_clause_patterns` compares the two definitions' hashes.

import Std (Empty, Void)

-- A tuple.

ability Courier where
  quote: (Text, Nat) → {Courier} Result Nat Text

def fakeCourier (prog: () → {Courier | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Courier.quote (postcode, weight), resume =>
      resume (if postcode == "ROCKALL" then Err "no service" else Ok (weight * 2))

def fakeCourierByHand (prog: () → {Courier | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Courier.quote parcel, resume =>
      let (postcode, weight) := parcel
      resume (if postcode == "ROCKALL" then Err "no service" else Ok (weight * 2))

test "a tuple" := fakeCourier (() => Courier.quote ("LEEDS", 21)) == Ok 42
test "a tuple, the other answer" := fakeCourier (() => Courier.quote ("ROCKALL", 21)) == Err "no service"

-- Records, a constructor, nested patterns and `_`, in a handler with state.

type Entry = { message: Text, count: Nat, urgent: Bool }

type Key: Type = | MkKey (code: Nat)

ability Desk where
  note: Entry → {Desk} ()
  total: Entry → {Desk} Nat
  unlock: Key → {Desk} Nat
  move: ((Nat, Nat), Key) → {Desk} Nat

def runDesk (start: Nat) (prog: () → {Desk | e} a): {e} (a, Nat) :=
  let run: Nat → {e} (a, Nat) :=
    handle prog() with
      | return result => state => (result, state)
      | Desk.note { count, .. }, resume => state => resume () (state + count)
      | Desk.total { message = _, count = extra, urgent = _ }, resume => state => resume (state + extra) state
      | Desk.unlock (MkKey code), resume => state => resume (code + state) state
      | Desk.move ((from, _), MkKey code), resume => state => resume (from + code) (state + 1)
  run start

def runDeskByHand (start: Nat) (prog: () → {Desk | e} a): {e} (a, Nat) :=
  let run: Nat → {e} (a, Nat) :=
    handle prog() with
      | return result => state => (result, state)
      | Desk.note entry, resume =>
        let { count, .. } := entry
        state => resume () (state + count)
      | Desk.total entry, resume =>
        let { message = _, count = extra, urgent = _ } := entry
        state => resume (state + extra) state
      | Desk.unlock key, resume =>
        let (MkKey code) := key
        state => resume (code + state) state
      | Desk.move request, resume =>
        let ((from, _), MkKey code) := request
        state => resume (from + code) (state + 1)
  run start

def deskWork(): {Desk} Nat :=
  let entry := { message = "in", count = 5, urgent = False }
  Desk.note entry
  let soFar := Desk.total entry
  let code := Desk.unlock (MkKey 100)
  soFar + code + Desk.move ((7, 8), MkKey 1000)

test "with state" := runDesk 1 deskWork == (11 + 106 + 1007, 7)
test "with state, by hand" := runDeskByHand 1 deskWork == runDesk 1 deskWork

-- An operation whose result type depends on its argument.

def Reply: Bool → Type
  | True => Nat
  | False => Text

ability Pick where
  pick: (b: Bool) → {Pick} Reply b
  pickFor: (request: (Bool, Nat)) → {Pick} Reply request.fst

def answer (n: Nat): (b: Bool) → Reply b
  | True => n
  | False => "text"

def picks (prog: () → {Pick} a): a :=
  handle prog() with
    | return result => result
    | Pick.pick b, resume => resume (answer 1 b)
    | Pick.pickFor (b, n), resume => resume (answer n b)

def picksByHand (prog: () → {Pick} a): a :=
  handle prog() with
    | return result => result
    | Pick.pick b, resume => resume (answer 1 b)
    | Pick.pickFor request, resume =>
      let (b, n) := request
      resume (answer n b)

test "a number" := picks (() => (Pick.pickFor (True, 6): Nat)) == 6
test "a text" := picks (() => (Pick.pickFor (False, 6): Text)) == "text"

-- A clause that never resumes.

ability Stop where
  stop: (Nat, Text) → {Stop} Empty

def stopped (prog: () → {Stop | e} Nat): {e} (Nat, Text) :=
  handle prog() with
    | return result => (result, "finished")
    | Stop.stop (code, reason), _ => (code, reason)

def stoppedByHand (prog: () → {Stop | e} Nat): {e} (Nat, Text) :=
  handle prog() with
    | return result => (result, "finished")
    | Stop.stop both, _ =>
      let (code, reason) := both
      (code, reason)

test "stopped" := stopped (() => Empty.absurd (Stop.stop (3, "tired"))) == (3, "tired")

-- `match reify` takes the same patterns, so a proof's clause reads as the
-- handler's does.

-- A computation whose first quote is for a parcel of no weight.
def QuotesNothing (t: () → {Courier} a): Prop := match reify t with
  | return _ => Void
  | Courier.quote (_, weight), _ => weight = 0

def QuotesNothingByHand (t: () → {Courier} a): Prop := match reify t with
  | return _ => Void
  | Courier.quote parcel, _ =>
    let (_, weight) := parcel
    weight = 0

theorem courierTwice ∀ (t: () → {Courier} a) (nothing: QuotesNothing t): fakeCourier t = fakeCourierByHand t :=
  match reify t with
    | return _ => nothing.impossible
    | Courier.quote (postcode, weight), rest => byComputing

theorem courierTwiceByHand ∀ (t: () → {Courier} a) (nothing: QuotesNothing t): fakeCourier t = fakeCourierByHand t :=
  match reify t with
    | return _ => nothing.impossible
    | Courier.quote parcel, rest =>
      let (postcode, weight) := parcel
      byComputing

-- In a statement, the pattern's names are the clause's own, not variables the
-- statement leaves to be bound for it.
theorem lightest: (handle Courier.quote ("LEEDS", 21) with
      | return result => result
      | Courier.quote (_, weight), resume => resume (Ok weight))
      = Ok 21 :=
  byComputing

def showQuote: Result Nat Text → Text
  | Ok pence => "Ok ${pence}"
  | Err reason => "Err ${reason}"

def main(): {IO} () :=
  IO.print (showQuote (fakeCourier (() => Courier.quote ("LEEDS", 21))))
  IO.print (showQuote (fakeCourier (() => Courier.quote ("ROCKALL", 21))))
  let (result, state) := runDesk 1 deskWork
  IO.print "${result} ${state}"
  IO.print (picks (() => (Pick.pickFor (False, 6): Text)))
  let (code, reason) := stopped (() => Empty.absurd (Stop.stop (3, "tired")))
  IO.print "${code} ${reason}"
