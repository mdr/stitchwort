-- A rule about every request to a service whose routes are made from endpoints
-- (`Route.serving`), one of which calls another service. Each route's proof is
-- the one line `Route.handles`, from what is proved of its handler. The handlers
-- and their parts have their own types, whatever the laws' row is: `saved` calls
-- nobody and doesn't read the clock, and `looked` never refuses.
-- (docs/guide, chapters 12, 15 and 16; SW-8745, SW-8746)
import Std (Clock, Fail, Http, Instant, List, Nat, Option, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Client, Endpoint, Hole, Origin, Path, Problem, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)

--| `place` is where the carrier last had it.
@[sql]
type Parcel = { id: Nat, place: Text }

@[sql]
type Note = { id: Nat, parcel: Nat, body: Text }

type Shop = { parcels: List Parcel, notes: List Note }

def Parcels.table: Sql.Table Shop Parcel := Sql.table .parcels (key := .id)
def Notes.table: Sql.Table Shop Note := Sql.table .notes (key := .id) |> .withMade .id

@[json]
type Place = { place: Text }

@[json]
type NewNote = { body: Text }

def Paths.parcel: Path Nat := Path.from "parcels" |> .hole (Hole.nat "id")

--| The carrier's call, which we make.
def Carrier.place: Endpoint Nat Place := Endpoint.on Get Paths.parcel Place

--| The desk's calls, which we answer.
def Desk.place: Endpoint Nat Place := Endpoint.on Get Paths.parcel Place
def Desk.look: Endpoint Nat Place := Endpoint.on Post (Paths.parcel |> .at "look") Place
def Desk.note: Endpoint (Nat, NewNote) SafeNat :=
  Endpoint.on Post (Paths.parcel |> .at "notes" |> .body NewNote) SafeNat (status := Status.created)

def placed (id: Nat): {Sql Shop, Fail, Throw ApiError} Place :=
  match (Parcels.table.all |> .whereIs .id id).first.fetch with
    | Some parcel => { place = parcel.place }
    | None => Http.refuse Status.notFound "no_parcel" "no parcel has that number"

def moving (id: Nat) (place: Text): Sql.Write Shop := Parcels.table.set [Sql.to .place place] .id (Sql.is id)

--| Saves what the carrier said. It calls nobody and never refuses, and its type says so.
def saved (id: Nat) (found: Place): {Sql Shop, Fail} () := match (moving id found.place).save with
  | Ok _ => ()
  | Err clash => Fail.fail "the place wasn't saved: ${clash}"

--| What is done with the carrier's answer.
def heard (id: Nat) (answer: Result Place Problem): {Client, Clock, Sql Shop, Fail, Throw ApiError} Place :=
  match answer with
    | Err _ => Http.refuse Status.serviceUnavailable "no_answer" "the carrier didn't answer"
    | Ok found =>
      saved id found
      found

--| Asks the carrier where the parcel is.
def looked (carrier: Origin) (id: Nat): {Client, Clock, Sql Shop, Fail, Throw ApiError} Place :=
  heard id (Carrier.place.call carrier id)

def adding (parcel: Nat) (new: NewNote): Sql.Add Shop := Notes.table.add (id => { id, parcel, body = new.body })

def noted (parcel: Nat) (new: NewNote): {Sql Shop, Fail, Throw ApiError} SafeNat := match (adding parcel new).save with
  | Ok _ => 1
  | Err _ => Http.refuse Status.unprocessable "not_saved" "the note could not be saved"

def respond (carrier: Origin) (request: Request): {Client, Clock, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Desk.place placed,
      Route.serving Desk.look (id => looked carrier id),
      Route.serving Desk.note ((parcel, new) => noted parcel new)
    ]
    request

theorem savedSteps ∀ [r: Type] [rule: Shop → Prop] (id: Nat) (found: Place) (moves: (moving id found.place).Keeps rule):
    Sql.Steps [r := r] rule (() => saved id found) :=
  now kept => moves.step kept (saved := byComputing) (refused := _ => .impossible)

theorem lookedSteps ∀ [rule: Shop → Prop] (carrier: Origin)
    (id: Nat) (moves: ∀ (place: Text) => (moving id place).Keeps rule):
    Sql.StepsCalling rule (() => looked carrier id) :=
  Sql.StepsCalling.call [call := () => Carrier.place.call carrier id] [next := heard id] (match
    | Err _ => _ _ => .impossible
    | Ok found =>
      Sql.StepsCalling.bind
        [first := () => saved id found]
        [next := _ => found]
        (Sql.StepsCalling.onlySql (savedSteps id found (moves found.place)))
        (_ _ _ => byComputing))

theorem placedReads ∀ (id: Nat): Sql.OnlyReads (() => placed id) := rule => cases

theorem notedSteps ∀ [rule: Shop → Prop] (parcel: Nat) (new: NewNote) (adds: (adding parcel new).Keeps rule):
    Sql.Steps rule (() => noted parcel new) :=
  now way kept => adds.step kept (saved := _ => byComputing) (refused := _ => .impossible)

--| Whatever is asked of the service, and whatever the carrier answers, it keeps any rule that its two writes keep.
theorem everyRequest ∀ [rule: Shop → Prop] (moves: ∀ (id: Nat) (place: Text) => (moving id place).Keeps rule)
    (adds: ∀ (parcel: Nat) (new: NewNote) => (adding parcel new).Keeps rule) (carrier: Origin) (request: Request)
    (shop: Shop) (way: Sql.Way) (now: Instant) (answers: Client.Answers) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcomeAt now (() => Client.given answers (() => respond carrier request))) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcomeAt now (() => Client.given answers (() => answer ()))))
    (error => before)
    (
      Route.handles (id =>
        (Sql.StepsCalling.mapAnswer (Sql.StepsCalling.noCallsOrClock (placedReads id rule))).keeps before),
      Route.handles (id => (Sql.StepsCalling.mapAnswer (lookedSteps carrier id (moves id))).keeps before),
      Route.handles ((parcel, new) =>
        (Sql.StepsCalling.mapAnswer (Sql.StepsCalling.noCallsOrClock (notedSteps parcel new (adds parcel new)))).keeps
            before),
      ()
    )

--| No request loses a note.
theorem noNoteIsLost ∀ (note: Note) (carrier: Origin) (request: Request) (shop: Shop) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: note ∈ shop.notes):
    Sql.keeps
      (shop => note ∈ shop.notes)
      shop
      way
      (Sql.outcomeAt now (() => Client.given answers (() => respond carrier request))) :=
  everyRequest
    (moves := id place shop after before done => rewrite (moving id place).savedIs shop after done then before)
    (adds := parcel new shop after id before done =>
      rewrite (adding parcel new).savedIs shop id after done then Inr before)
    carrier
    request
    shop
    way
    now
    answers
    before
