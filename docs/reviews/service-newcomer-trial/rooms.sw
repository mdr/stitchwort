-- Room bookings for one day. POST /bookings/check takes the day's bookings and one wanted,
-- and says whether it fits, or which it clashes with, and the free slots either way.
import Std (byDecision, Clock, Fail, Http, IO, Json, List, Nat, Option, Text, Throw)
import Std.Http (ApiError, Hole, Path, Route, Status)
import Std.Http.Method (Get, Post)

--| A stretch of one day in minutes after midnight, never empty and never past midnight.
@[json]
type Span = {
  @[json.digits] start: Nat,
  @[json.digits] finish: Nat,
  ok: start < finish ∧ finish ≤ 1440
}

def Span.make (start finish: Nat): Option Span :=
  if h: start < finish ∧ finish ≤ 1440 then Some { start, finish, ok = h } else None

--| Two spans share at least a minute. Meeting end to start is not overlapping.
def Span.overlaps (a b: Span): Bool := a.start < b.finish && b.start < a.finish

def Span.length (span: Span): Nat := span.finish - span.start

@[json]
type Booking = { who: Text, span: Span, note: Option Text }

@[json]
type Ask = { existing: List Booking, wanted: Booking }

@[json, json.tag "verdict"]
type Verdict =
  | @[json.name "fits"] Fits (booked: Booking) (free: List Span)
  | @[json.name "clashes"] Clashes (clashing: List Booking) (free: List Span)

--| The hours the room is open: 08:00 to 18:00.
def openHours: Span := { start = 480, finish = 1080, ok = byDecision }

--| The existing bookings that share a minute with the wanted span.
def clashes (existing: List Booking) (wanted: Span): List Booking := existing.filter (b => b.span.overlaps wanted)

--| The stretches of the open hours that no booking touches.
def free (bookings: List Booking): List Span :=
  let points :=
    [openHours.start, openHours.finish, ..bookings.flatMap (b => [b.span.start, b.span.finish])]
      |> .filter (p => openHours.start ≤ p && p ≤ openHours.finish)
      |> .toSet
      |> .toList
  points.zip (points.drop 1)
    |> .filterMap ((a, b) => Span.make a b)
    |> .filter (gap => bookings.all (b => !(gap.overlaps b.span)))

def decide (existing: List Booking) (wanted: Booking): Verdict := match clashes existing wanted.span with
  | [] => Fits wanted (free [wanted, ..existing])
  | found => Clashes found (free existing)

ability Now where
  minute: () → {Now} Nat

--| Runs a computation with the time fixed, for tests.
def Now.fixed (at: Nat) (prog: () → {Now | e} r): {e} r :=
  handle prog() with
    | return x => x
    | Now.minute (), k => k at

def check (minLength: Option Nat) (ask: Ask): {Throw ApiError, Now} Verdict :=
  let now := Now.minute ()
  if ask.wanted.span.start < now then
    Http.refuse Status.unprocessable "already_started" "that time has gone: it is minute ${now} of the day"
  if ask.wanted.span.start < openHours.start || openHours.finish < ask.wanted.span.finish then
    Http.refuseWith Status.unprocessable "room_closed" "the room is open from 08:00 to 18:00" (Json.encode openHours)
  let shortest := minLength.getOrElse 1
  match decide ask.existing ask.wanted with
    | Fits booked gaps => Fits booked (gaps.filter (gap => gap.length ≥ shortest))
    | Clashes found gaps => Clashes found (gaps.filter (gap => gap.length ≥ shortest))

def Paths.check: Path (Option Nat, Ask) := Path.from "bookings" |> .at "check" |> .query (Hole.nat "min") |> .body Ask

--| The routes, given a way to read the minute of the day. A row can't be a type's argument, so
--| the handlers' own ability is handled inside each, from the clock passed in.
def routes (clock: () → {e} Nat): Http.Routes e := [
  Route.on Post Paths.check ((minLength, ask) => Http.ok (Now.fixed (clock ()) (() => check minLength ask))),
  Route.fixed Get (Path.from "hours") (() => Http.ok openHours)
]

def booking (who: Text) (start finish: Nat): {Fail} Booking :=
  { who, span = (Span.make start finish).orFail "not a span", note = None }

def atNine: Http.Routes e := routes (() => 540)

def asked (existing: List Booking) (wanted: Booking): Http.Request :=
  Http.Test.post "/bookings/check" ({ existing, wanted }: Ask)

def answerText (request: Http.Request): Option Text := (atNine.answer request).body.toText

test "a free hour fits, and the free slots are what is left" :=
  atNine.answer (asked [booking "ada" 540 600] (booking "bob" 600 660))
    == Http.ok (Fits (booking "bob" 600 660) [(Span.make 480 540).orFail "", (Span.make 660 1080).orFail ""])

test "a clash names the bookings in the way" :=
  answerText (asked [booking "ada" 540 600, booking "cy" 700 720] (booking "bob" 590 660))
    == Some
        "{\"verdict\":\"clashes\",\"clashing\":[{\"who\":\"ada\",\"span\":{\"start\":540,\"finish\":600}}],\"free\":[{\"start\":480,\"finish\":540},{\"start\":600,\"finish\":700},{\"start\":720,\"finish\":1080}]}"

test "only free slots of at least two hours" :=
  (atNine.answer
    (Http.Test.post "/bookings/check?min=120"
      ({ existing = [booking "ada" 540 600], wanted = booking "bob" 600 660 }: Ask)))
    == Http.ok (Fits (booking "bob" 600 660) [(Span.make 660 1080).orFail ""])

test "a span that ends before it starts never reaches the handler" :=
  answerText
    (Http.Test.postText "/bookings/check"
        "{\"existing\":[],\"wanted\":{\"who\":\"bob\",\"span\":{\"start\":700,\"finish\":650}}}")
    == Some "{\"code\":\"bad_body\",\"message\":\"wanted.span: `Span` needs start < finish ∧ finish ≤ 1440\"}"

test "out of hours is refused, with the hours" :=
  answerText (asked [] (booking "bob" 1000 1100))
    == Some
        "{\"code\":\"room_closed\",\"message\":\"the room is open from 08:00 to 18:00\",\"details\":{\"start\":480,\"finish\":1080}}"

test "each way of going wrong has its status" :=
  [
    asked [] (booking "bob" 500 530),
    asked [] (booking "bob" 1000 1100),
    Http.Test.postText "/bookings/check" "{\"existing\":[]}",
    Http.Test.postText "/bookings/check?min=long" "{}",
    Http.Test.get "/bookings/check",
    Http.Test.get "/hours"
  ].map
    (request => (atNine.answer request).status.code)
    == [422, 422, 400, 400, 405, 200]

--| The minute of the day now, in UTC.
def minuteNow (): {Clock} Nat :=
  let now := Clock.now ()
  now.hour * 60 + now.minute

def main(): {IO, Fail, Partial} () := Clock.real (() => Http.serve (port := 8432) (routes minuteNow))

--| A free slot shares no minute with any booking.
theorem freeTouchesNone ∀ (bookings: List Booking) (gap: Span) (other: Booking)
    (isFree: gap ∈ free bookings)
    (among: other ∈ bookings):
    gap.overlaps other.span = False :=
  let passes := (List.memFilterElim _ _ isFree).right
  let clear := List.allMember _ bookings passes other among
  cases

--| A booking that is accepted shares no minute with any existing one.
theorem fitsClashesWithNone ∀ (existing: List Booking) (wanted booked other: Booking) (gaps: List Span)
    (accepted: decide existing wanted = Fits booked gaps)
    (among: other ∈ existing):
    other.span.overlaps wanted.span = False :=
  match none: clashes existing wanted.span with
    | [] =>
      if hit: other.span.overlaps wanted.span then
        let kept: other ∈ clashes existing wanted.span := List.memFilterIntro existing _ among hit
        rewrite none at kept then cases
      else cases

--| Whatever the time and whatever is asked, a booking the handler accepts shares no minute with an existing one.
theorem checkClashesWithNone ∀ (ask: Ask) (now: Nat) (minLength: Option Nat) (booked other: Booking) (gaps: List Span)
    (answered: Throw.toResult (() => Now.fixed now (() => check minLength ask)) = Ok (Fits booked gaps))
    (among: other ∈ ask.existing):
    other.span.overlaps ask.wanted.span = False :=
  if early: ask.wanted.span.start < now then cases
  else if closed: ask.wanted.span.start < openHours.start || openHours.finish < ask.wanted.span.finish then cases
  else
    match decided: decide ask.existing ask.wanted with
      | Fits found free => fitsClashesWithNone ask.existing ask.wanted found other free decided among
      | Clashes _ _ => cases
