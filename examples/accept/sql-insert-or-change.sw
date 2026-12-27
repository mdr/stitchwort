-- A table kept in step with somebody else's list: each item is added, or takes
-- the place of the row with its id, in one statement (`insertOrChange`), while
-- notes of our own refer to the rows. That an item saved a second time changes
-- nothing is proved. (Of a whole list that is so when each is saved,
-- `putAllInTwice`; here one may be refused for its receipt.) An item that the database can't hold is known by
-- `refused` before anything is sent, so the rest of the list is still stored.
import Std (Fail, List, Nat, Option, Result, Sql, Text, Throw, auto)
import Std.Sql.Clash (Taken, StillUsed, CantHold)
import Std.Sql.Way (Kept)

--| A refund as the payment company tells it. `receipt` is no other refund's.
@[sql]
type Refund = { id: Text, pence: Nat, status: Text, receipt: Option Nat }

--| What somebody here wrote about a refund.
@[sql]
type Note = { id: Nat, refund: Text, text: Text }

type Desk = { refunds: List Refund, notes: List Note }

def Desk.refundOf: Sql.Link Desk Note Refund := Sql.link .notes .refund (to := .refunds) (key := .id)

def Refunds.table: Sql.Table Desk Refund :=
  Sql.table .refunds (key := .id) |> .withUnique .receipt |> .referredToBy Desk.refundOf

def Notes.table: Sql.Table Desk Note := Sql.table .notes (key := .id) |> .refersBy Desk.refundOf

--| Stores the refunds that can be, and answers the ids of the others.
def store (refunds: List Refund): {Sql Desk, Fail, Throw r} List Text := refunds.filterMap (refund =>
  match (Refunds.table.insertOrChange refund).save with
    | Ok _ => None
    | Err _ => Some refund.id)

def desk: Desk := {
  refunds = [
    { id = "re_1", pence = 500, status = "pending", receipt = None },
    { id = "re_2", pence = 900, status = "paid", receipt = Some 7 }
  ],
  notes = [{ id = 1, refund = "re_1", text = "rang about it" }]
}

def told: List Refund := [
  { id = "re_1", pence = 500, status = "paid", receipt = Some 8 },
  { id = "re_9", pence = 9223372036854775808, status = "paid", receipt = None },
  { id = "re_3", pence = 250, status = "pending", receipt = None }
]

test "one is changed under its note, one is new, one can't be held; again, and nothing changes" :=
  let (after, unheld) := Sql.onModel desk Kept (() => Fail.toResult (() => Throw.never (() => store told)))
  unheld == Ok ["re_9"]
    ∧ after.refunds.map .id == ["re_3", "re_1", "re_2"]
    ∧ after.refunds.map .status == ["pending", "paid", "paid"]
    ∧ after.notes == desk.notes
    ∧ (Sql.onModel after Kept (() => Fail.toResult (() => Throw.never (() => store told)))).fst == after

test "another refund's receipt is taken, and a value that can't be held is known before sending" :=
  let write := (receipt: Nat) =>
    Refunds.table.insertOrChange { id = "re_1", pence = 500, status = "paid", receipt = Some receipt }
  (write 7).apply desk == Err (Taken "refunds")
    ∧ (write 7).refused == None
    ∧ (write 9223372036854775808).refused == Some (CantHold "refunds" "receipt" Sql.Unheld.OutsideBigint)

test "taking the row away to put it back would be refused, for a note refers to it" :=
  let refund: Refund := { id = "re_1", pence = 500, status = "paid", receipt = None }
  let two := Refunds.table.delete .id (Sql.is refund.id) |> .then (Refunds.table.insert refund)
  two.apply desk == Err (StillUsed "refunds" "notes" "refund")
    ∧ (Refunds.table.insertOrChange refund).apply desk == Ok { desk | refunds = [refund, ..desk.refunds.drop 1] }

test "what is sent" :=
  let write := Refunds.table.insertOrChange { id = "re_1", pence = 500, status = "paid", receipt = Some 8 }
  (write.steps.map .statement.text).drop 1
    == ["insert into \"refunds\" (\"id\", \"pence\", \"status\", \"receipt\") values ($1, $2, $3, $4) on conflict (\"id\") do update set \"pence\" = excluded.\"pence\", \"status\" = excluded.\"status\", \"receipt\" = excluded.\"receipt\""]

--| Saved again, it is saved again, and changes nothing.
theorem twiceIsOnce ∀ (before after: Desk) (refund: Refund)
    (saved: (Refunds.table.insertOrChange refund).apply before = Ok after):
    (Refunds.table.insertOrChange refund).apply after = Ok after :=
  Refunds.table.insertOrChangeTwice before after refund saved (_ _ _ => byComputing)

--| Every refund with another id is as it was, and so are the notes.
theorem othersStay ∀ (before after: Desk) (refund other: Refund)
    (saved: (Refunds.table.insertOrChange refund).apply before = Ok after)
    (there: other ∈ before.refunds)
    (another: Refunds.table.key.clash other refund = False):
    other ∈ after.refunds ∧ after.notes = before.notes :=
  (
    (Refunds.table.insertOrChangeRow before after refund saved other).backward (Inr (there, another)),
    Refunds.table.insertOrChangeKeeps before after refund (.notes) (rows => byComputing) saved
  )

--| A refund with no receipt is always saved, however many notes refer to it.
theorem neverRefused ∀ (desk: Desk) (refund: Refund) (keyed: Refunds.table.Keyed desk)
    (whole: Desk.refundOf.back.intact desk = True)
    (none: refund.receipt = None)
    (fits: (Refunds.table.insertOrChange refund).refused = None):
    (Refunds.table.insertOrChange refund).apply desk = Ok ((Refunds.table.insertOrChange refund).does desk) :=
  Refunds.table.insertOrChangeSucceeds desk refund keyed fits
    (unique member =>
      match member with
        | Inl isReceipt => rewrite <- isReceipt then (List.anyReadsFalse _ _).backward (r there => rewrite none)
        | Inr more => more.impossible)
    (reference more => more.impossible)
    (referrer member =>
      match member with
        | Inl isLink =>
          rewrite <- isLink then
            Sql.Table.insertOrChangeStillThere Refunds.table Desk.refundOf refund whole byComputing
              (any => byComputing)
              (rows => byComputing)
        | Inr more => more.impossible)

--| Each id and receipt is one refund's, and every note's refund is there.
def Desk.Sound (desk: Desk): Prop := Refunds.table.Enforced desk ∧ Notes.table.Enforced desk

theorem refundsKeep: Refunds.table.Keeps Desk.Sound := _ _ _ _ => auto

theorem putKeeps ∀ (refund: Refund): (Refunds.table.insertOrChange refund).Keeps Desk.Sound := now after before done =>
  refundsKeep.insertOrChange before done

--| A sync keeps that, stopped anywhere, with other requests between its writes.
theorem storeSteps ∀ [r: Type] (refunds: List Refund): Sql.Steps [r := r] Desk.Sound (() => store refunds) :=
  Sql.Steps.filterMap (refund now kept =>
    (putKeeps refund).step kept (saved := byComputing) (refused := _ => byComputing))
