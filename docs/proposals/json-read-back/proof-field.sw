-- The condition as a proof field of the type (../json-read-back.md): then
-- `Json.IsFaithful`, the law there is, holds with nothing asked of a value.
import Std (Bool, Clock, Decidable, Fail, Instant, Json, List, Option, Result, SafeNat, Text)

@[json, json.names "snake_case"]
type Reason = | Completed | NotPlanned | @[json.other] Other (word: Text)

def Reason.isNew: (reason: Reason) → Bool
  | Other word => word ∉ ["completed", "not_planned"]
  | _ => True

@[json]
type Payment = {
  id: Text,
  amount: SafeNat,
  created: Instant,
  reason: Reason,
  note: Option Text,
  dated: created.inTextRange,
  known: reason.isNew
}

theorem Reason.back ∀ (reason: Reason) (new: reason.isNew): Json.valueOf (Json.dataOf reason) = Ok reason :=
  match reason with
    | Completed | NotPlanned => byComputing
    | Other word =>
      rewrite List.lookupNone
        [("completed", Completed), ("not_planned", NotPlanned)]
        word
        (List.notMemOfNotIn word ["completed", "not_planned"] new)

theorem Payment.faithful: Json.IsFaithful Payment :=
  let note := Json.faithfulOption Json.faithfulText
  {
    whole = byComputing,
    fits = (scope payment =>
      let reason: Json.fits (scope.inside (Json.shapeOf Payment)) (Json.shapeOf Reason) (Json.dataOf payment.reason) :=
        match payment.reason with | Completed | NotPlanned | Other _ => byComputing
      rewrite payment.amount.fits, reason, note.fits (scope.inside (Json.shapeOf Payment)) payment.note),
    back = (payment =>
      let created: Instant.read payment.created.text = Some payment.created :=
        Instant.readText payment.created payment.dated.read
      let reason := Reason.back payment.reason payment.known
      rewrite SafeNat.ofNatOfValue payment.amount,
          created,
          payment.dated,
          reason,
          note.back payment.note,
          payment.known)
  }

theorem Payment.readBack ∀ (payment: Payment): Json.decodeText (Json.encodeText payment) = Ok payment :=
  Payment.faithful.textReadBack payment byComputing byComputing byComputing

--| Nothing that was read before is refused for the two proof fields: what is
--| read is always in range, and a known word is read as its own case.
test "reading, and the form, are as without the proof fields" :=
  let read := (reason: Text) =>
    (Json.decodeText "{\"id\":\"a\",\"amount\":1,\"created\":\"2026-12-24T14:08:01Z\",\"reason\":\"${reason}\"}": Result
        Payment Json.Error).map
      (.reason)
  [read "lost", read "completed"] == [Ok (Other "lost"), Ok Completed]
    ∧ Json.outline Payment
      == "{id: Text, amount: SafeNat, created: Text(date-time), reason: (\"completed\" | \"not_planned\" | Text), note?: Text}"

def Payment.now (id: Text) (amount: SafeNat): {Clock, Fail} Payment :=
  let created := Clock.now ()
  if dated: created.inTextRange then
    { id, amount, created, reason = Completed, note = None, dated, known = byComputing }
  else Fail.fail "the clock is outside the years 1 to 9999"

-- Whole seconds need a longer proof, since the fact is about the very moment
-- that is read.
@[json]
type Loan = {
  borrower: Text,
  @[json.as Json.seconds] taken: Instant,
  whole: Instant.ofSeconds taken.toSeconds = taken
}

def Loan.again (borrower: Text) (read: Instant): Result Loan Std.Described.Refusal :=
  if whole: Instant.ofSeconds read.toSeconds = read then Ok { borrower, taken = read, whole }
  else Std.Described.refuseRule "`Loan` needs Instant.ofSeconds taken.toSeconds = taken"

theorem Loan.faithful: Json.IsFaithful Loan := {
  whole = byComputing,
  fits = (scope loan => byComputing),
  back = (loan =>
    J
      (read _ => Loan.again loan.borrower read = Ok loan)
      (Decidable.elimEq _ _ _ _ (_ => byComputing) (over => (over loan.whole).impossible))
      loan.whole.flipped)
}
