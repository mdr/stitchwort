namespace Tracking.Laws

import Std (Clock, Fail, Instant, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Client, Origin, Unanswered)
import Tracking.Api (NewNote, Wanted)
import Tracking.Carrier (Sendcloud, ShipmentPage)
import Tracking.Service (listed, noted, noting, shown, synced)
import Tracking.Store (Note, Parcel, Parcels, Shop, Sync, Syncs, keepNewer, lastSync, parcelById, parcelByNumber)
import Tracking.Sync (Report, finish, keepPage, overlap, pageCame, keepRead, pages, syncUpTo)
import Tracking.Sync (ShipmentPage.rows)

--| The note is there, word for word, and so is the parcel it was written about.
def Noted (note: Note) (shop: Shop): Prop := note ∈ shop.notes ∧ ∃ (p ∈ shop.parcels) => p.id = note.parcel

theorem sameId ∀ (p q: Parcel) (clash: Parcels.table.key.clash p q): p.id = q.id := cases

theorem savingKeepsNoted ∀ (note: Note) (parcel: Parcel): (Parcels.table.insertOrChange parcel).Keeps (Noted note) :=
  shop after before saved =>
    let (there, p, among, its) := before
    let rows := Parcels.table.insertOrChangeRow shop after parcel saved
    let notes := Parcels.table.insertOrChangeKeeps shop after parcel (.notes) (_ => byComputing) saved
    (
      rewrite notes then there,
      match clashing: Parcels.table.key.clash p parcel with
        | True => (parcel, (rows parcel).backward (Inl byComputing), rewrite <- sameId p parcel clashing then its)
        | False => (p, (rows p).backward (Inr (among, clashing)), its)
    )

def KeptBySaving (rule: Shop → Prop): Prop := ∀ (parcel: Parcel) => (Parcels.table.insertOrChange parcel).Keeps rule

theorem keepNewerSteps ∀ [rule: Shop → Prop] [r: Type]
    (saving: KeptBySaving rule) (parcel: Parcel):
    Sql.StepsWithClock [r := r] rule (() => keepNewer parcel) :=
  Sql.StepsWithClock.transaction (now way kept =>
    match (parcelById parcel.id).first.means way now with
      | None => now kept => (saving parcel).step kept (saved := byComputing) (refused := _ => byComputing)
      | Some row =>
        match row.updated ≥ parcel.updated with
          | True => byComputing
          | False => now kept => (saving parcel).step kept (saved := byComputing) (refused := _ => byComputing))

theorem keepReadSteps ∀ [rule: Shop → Prop] [r: Type]
    (saving: KeptBySaving rule) (row: Result Parcel Text):
    Sql.StepsCalling [r := r] rule (() => keepRead row) :=
  match row with
    | Ok parcel =>
      match (Parcels.table.insertOrChange parcel).refused with
        | Some _ => _ _ => byComputing
        | None => Sql.StepsCalling.noCalls (keepNewerSteps saving parcel)
    | Err _ => _ _ => byComputing

theorem keepPageSteps ∀ [rule: Shop → Prop] [r: Type]
    (saving: KeptBySaving rule) (rows: List (Result Parcel Text)):
    Sql.StepsCalling [r := r] rule (() => keepPage rows) :=
  Sql.StepsCalling.map [f := keepRead] (row => keepReadSteps saving row)

theorem pageCameSteps ∀ [rule: Shop → Prop] [r: Type]
    (saving: KeptBySaving rule) (rest: Option Text → {Client, Clock, Sql Shop, Fail, Throw r} Report)
    (others: ∀ (next: Option Text) => Sql.StepsCalling rule (() => rest next))
    (answer: Result (ShipmentPage, Option Text) Text):
    Sql.StepsCalling rule (() => pageCame rest answer) :=
  match answer with
    | Err _ => _ _ => byComputing
    | Ok (page, next) =>
      Sql.StepsCalling.bind [first := () => keepPage [r := r] page.rows] (keepPageSteps saving page.rows) (kept =>
        match next with
          | None => _ _ => byComputing
          | Some cursor =>
            Sql.StepsCalling.bind [first := () => rest (Some cursor)] (others _) (_ => _ _ => byComputing))

theorem pagesSteps ∀ [rule: Shop → Prop] [r: Type]
    (saving: KeptBySaving rule)
    (api: Origin) (after: Option Instant) (left: Nat) (cursor: Option Text):
    Sql.StepsCalling [r := r] rule (() => pages api after left cursor) :=
  match left with
    | 0 => _ _ => byComputing
    | Succ left =>
      let rest := (next: Option Text) => pages [r := r] api after left next
      Sql.StepsCalling.call
        [call := () => Sendcloud.page api after cursor]
        [next := pageCame rest]
        (pageCameSteps saving rest (next => pagesSteps saving api after left next))

--| The time of the last sync isn't about any parcel or note.
def KeptByFinishing (rule: Shop → Prop): Prop := ∀ (at: Sync) => (Syncs.table.insertOrChange at).Keeps rule

theorem finishSteps ∀ [rule: Shop → Prop]
    (finishing: KeptByFinishing rule)
    (began: Instant) (report: Report) [r: Type]:
    Sql.StepsWithClock [r := r] rule (() => finish began report) :=
  match report.broke with
    | Some _ => byComputing
    | None => now kept => (finishing _).step kept (saved := byComputing) (refused := _ => .impossible)

theorem syncSteps ∀ [rule: Shop → Prop] [r: Type]
    (saving: KeptBySaving rule)
    (finishing: KeptByFinishing rule)
    (most: Nat) (api: Origin):
    Sql.StepsCalling [r := r] rule (() => syncUpTo most api) :=
  Sql.StepsCalling.bind [first := () => Clock.now ()] (_ _ _ => byComputing) (began =>
    Sql.StepsCalling.bind [first := () => lastSync.first.fetch] (_ _ _ _ _ => byComputing) (last =>
      let after := last.map (last => last.started.minus overlap)
      Sql.StepsCalling.bind
        [first := () => pages [r := r] api after most None]
        (pagesSteps saving api after most None)
        (report => Sql.StepsCalling.noCalls (finishSteps finishing began report))))

theorem finishingKeepsNoted ∀ (note: Note): KeptByFinishing (Noted note) := at shop after before saved =>
  let notes := Syncs.table.insertOrChangeKeeps shop after at (.notes) (_ => byComputing) saved
  let parcels := Syncs.table.insertOrChangeKeeps shop after at (.parcels) (_ => byComputing) saved
  (rewrite notes then before.left, rewrite parcels then before.right)

def KeptByNoting (rule: Shop → Prop): Prop :=
  ∀ (parcel: Nat) (body: Text) (now: Instant) => (noting parcel body now).Keeps rule

theorem notingKeepsNoted ∀ (note: Note): KeptByNoting (Noted note) := parcel body now shop after made before saved =>
  rewrite (noting parcel body now).savedIs shop made after saved then (Inr before.left, before.right)

theorem notedSteps ∀ [rule: Shop → Prop]
    (notes: KeptByNoting rule)
    (number: Text) (new: NewNote):
    Sql.StepsCalling rule (() => noted number new) :=
  Sql.StepsCalling.noCalls (now =>
    Sql.StepsWithClock.transaction (now' way kept =>
      match (parcelByNumber number).first.means way now' with
        | None => byComputing
        | Some parcel => now' way kept =>
          (notes parcel.id new.body now).step kept (saved := _ => byComputing) (refused := _ => .impossible)))

theorem syncedSteps ∀ [rule: Shop → Prop]
    (saving: KeptBySaving rule)
    (finishing: KeptByFinishing rule)
    (most: Nat) (api: Origin):
    Sql.StepsCalling rule (() => synced most api) :=
  Sql.StepsCalling.bind [first := () => syncUpTo most api] (syncSteps saving finishing most api) (report =>
    match report.broke with
      | None => _ _ => byComputing
      | Some _ => _ _ => .impossible)

theorem listedReads ∀ [rule: Shop → Prop] (wanted: Wanted): Sql.StepsCalling rule (() => listed wanted) :=
  Sql.StepsCalling.noCalls ((rule => cases: Sql.OnlyReadsWithClock (() => listed wanted)) rule)

theorem shownReads ∀ [rule: Shop → Prop] (number: Text): Sql.StepsCalling rule (() => shown number) :=
  Sql.StepsCalling.noCalls
    ((rule => cases then Sql.StepsWithClock.transaction cases: Sql.OnlyReadsWithClock (() => shown number)) rule)

--| One thing the shop's programs do: a route's handler, or the worker's sync.
type Doing =
  | Syncing (answers: Client.Answers)
  | Listing (wanted: Wanted)
  | Showing (number: Text)
  | Noting (number: Text) (new: NewNote)
  | Working (answers: Client.Answers)

def play (most: Nat) (api: Origin) (what: (Instant, Doing)) (): {Sql Shop} () :=
  let (now, doing) := what
  let run := (answers: Client.Answers) (prog: () → {Client, Clock, Sql Shop, Fail, Throw ApiError} ()) =>
    let _ := Sql.outcomeAt now (() => Client.given answers prog) ()
    ()
  let none: Client.Answers := _ _ => Err (Unanswered.NotSent "no call is made")
  match doing with
    | Syncing answers => run answers (() =>
      let _ := synced most api
      ())
    | Listing wanted => run none (() =>
      let _ := listed wanted
      ())
    | Showing number => run none (() =>
      let _ := shown number
      ())
    | Noting number new => run none (() =>
      let _ := noted number new
      ())
    | Working answers => run answers (() =>
      let _ := syncUpTo most api
      ())

theorem unread ∀ [rule: Shop → Prop] [a: Type] (prog: () → {Client, Clock, Sql Shop, Fail, Throw ApiError} a)
    (steps: Sql.StepsCalling rule prog):
    Sql.StepsCalling rule (() =>
      let _ := prog ()
      ()) :=
  Sql.StepsCalling.bind [first := prog] steps (_ => _ _ => byComputing)

--| **No sync loses a note.** However many requests and syncs there are, however their steps fall between one
--| another, whatever the carrier answers, and wherever one stops, a note that was there is there, word for word, and
--| so is its parcel.
theorem noNoteIsLost ∀ (note: Note) (most: Nat) (api: Origin) (shop: Shop) (turns: List (Sql.Turn (Instant, Doing)))
    (before: Noted note shop):
    Noted note (Sql.mixed (play most api) shop turns).now :=
  Sql.everyMixtureKeeps
    (Noted note)
    (play most api)
    shop
    turns
    (what way now kept =>
      let saving := savingKeepsNoted note
      let finishing := finishingKeepsNoted note
      match what with
        | (time, Syncing answers) =>
          Sql.keepsMap (_ => ()) ((unread (() => synced most api) (syncedSteps saving finishing most api)).keeps kept)
        | (time, Listing wanted) =>
          Sql.keepsMap (_ => ()) ((unread (() => listed wanted) (listedReads wanted)).keeps kept)
        | (time, Showing number) =>
          Sql.keepsMap (_ => ()) ((unread (() => shown number) (shownReads number)).keeps kept)
        | (time, Noting number new) =>
          Sql.keepsMap
            (_ => ())
            ((unread (() => noted number new) (notedSteps (notingKeepsNoted note) number new)).keeps kept)
        | (time, Working answers) =>
          Sql.keepsMap (_ => ()) ((unread (() => syncUpTo most api) (syncSteps saving finishing most api)).keeps kept))
    before

--| There are shops with a note, so the theorem isn't about nothing.
theorem somebodyNoted ∀ (note: Note) (parcel: Parcel)
    (its: parcel.id = note.parcel):
    Noted note { parcels = [parcel], notes = [note], syncs = [] } :=
  (Inl byComputing, parcel, Inl byComputing, its)
