--| What a return promises: the copy is on the shelf again, or it waits for the first who reserved the book.
namespace Lending.Passing
import Lending.Api (..)
import Lending.Handlers (..)
import Lending.Model (..)
import Lending.Model (Copies, Loans)
import Lending.Rules (..)
import Lending.Service (..)
import Std (Bool, Date, List, Nat, Option, Ord, Result, Sql, Void)
import Std.Ordering (Less, Equal)

--| The member still waits for a copy of the book.
def waits (book: Nat) (reservation: Reservation): Prop := reservation.book = book ∧ reservation.copy = None

--| Nobody has the copy any more. If nobody waited for the book the copy is free, and otherwise it is kept for the one
--| who reserved the book first.
def Library.Passed (library left: Library) (back: Returned): Prop :=
  (∀ (loan ∈ left.loans) => loan.returned = None → loan.copy ≠ back.copy)
    ∧ (∃ (copy ∈ library.copies) => copy.id = back.copy
      ∧ (match back.keptFor with
        | None => ∀ (other ∈ library.reservations) => ¬waits copy.book other
        | Some member =>
          ∃ (first ∈ library.reservations) => waits copy.book first
            ∧ first.member = member
            ∧ (∀ (other ∈ library.reservations) => waits copy.book other → first.id ≤ other.id)
            ∧ { first | copy = Some copy.id } ∈ left.reservations))

--| After a return nobody has the copy: who had it was the only one.
theorem nobodyHasIt ∀ (library after: Library) (id: Nat) (day: Date) (loan: Loan) (before: library.Sound)
    (there: loan ∈ library.loans)
    (its: loan.id = id)
    (wasOut: loan.returned = None)
    (done: (giveBack id day).apply library = Ok after):
    ∀ (other ∈ after.loans) => other.returned = None → other.copy ≠ loan.copy :=
  rewrite (giveBack id day).savedIs library after done then
    (other inOther isOut same =>
      match List.memMapIf _ _ _ other inOther with
        | (old, _, Inl (_, isBack)) => Void.impossible (Option.someNotNone day (rewrite isBack at isOut then isOut))
        | (old, inOld, Inr (another, isOld)) =>
          let one: other = loan := before.right.left other (rewrite isOld then inOld) loan there isOut wasOut same
          let found: old.id = id := rewrite <- isOld, one then its
          Void.impossible (rewrite Sql.isFinds .id old found at another then Bool.trueNotFalse another))

theorem waitingRow ∀ (library: Library) (book: Nat) (other: Reservation)
    (there: other ∈ library.reservations) (waiting: waits book other):
    other ∈ (queue book).rows library :=
  List.memFilterIntro _ _
    (List.memFilterIntro _ _ there (Sql.isFinds .book other waiting.left))
    (Sql.isNullFinds .copy other waiting.right)

--| Where the queue has nobody, nobody waits.
theorem nobodyWaits ∀ (library: Library) (book: Nat) (way: Sql.Way)
    (none: (queue book).first.means way library = None):
    ∀ (other ∈ library.reservations) => ¬waits book other :=
  other there waiting =>
    let row := waitingRow library book other there waiting
    Void.impossible
      (rewrite (queue book).firstNone way library (unlimited => Option.someNotNone 0 unlimited.flipped) none at row then
        row)

theorem earlierId ∀ (book: Nat) (a b: Reservation) (earlier: (queue book).inOrder a b): a.id ≤ b.id :=
  match ids: Ord.compare a.id b.id with
    | Less => arithmetic [Nat.lessOfCompare _ _ ids]
    | Equal => arithmetic [Nat.compareEqual _ _ ids]

--| The first of the queue is the one who reserved first.
theorem firstWaits ∀ (library: Library) (book: Nat) (way: Sql.Way) (next: Reservation)
    (found: (queue book).first.means way library = Some next):
    next ∈ library.reservations
      ∧ waits book next
      ∧ (∀ (other ∈ library.reservations) => waits book other → next.id ≤ other.id) :=
  let (r, inRows, shown, before) :=
    (queue book).firstBefore library next (rewrite <- found then (queue book).firstAllowed way library)
  let (inBook, noCopy) := List.memFilterElim _ _ inRows
  let (there, sameBook) := List.memFilterElim _ _ inBook
  rewrite <- shown then
    (
      there,
      (Sql.isSound .book book r sameBook, Sql.isNullSound .copy r noCopy),
      other isThere waiting => earlierId book r other (before other (waitingRow library book other isThere waiting))
    )

theorem backAlone ∀ (library after: Library) (id: Nat) (day: Date)
    (done: (giveBack id day).apply library = Ok after):
    after.reservations = library.reservations :=
  rewrite (giveBack id day).savedIs library after done

theorem keptAlone ∀ (library after: Library) (id copy: Nat)
    (done: (keep id copy).apply library = Ok after):
    after.loans = library.loans :=
  rewrite (keep id copy).savedIs library after done

theorem isKept ∀ (library after: Library) (next: Reservation) (copy: Nat)
    (there: next ∈ library.reservations)
    (done: (keep next.id copy).apply library = Ok after):
    { next | copy = Some copy } ∈ after.reservations :=
  let made := List.memMapIntro library.reservations next there (r =>
    if ((Sql.is next.id).on .id).holds r then { r | copy = Some copy } else r)
  rewrite (keep next.id copy).savedIs library after done then rewrite Sql.isFinds .id next byComputing at made then made

--| (e) What a return answers is so, and it keeps the other rules.
theorem returnedPasses ∀ (library: Library) (way: Sql.Way) (day: Date) (id: Nat) (before: library.Sound):
    Sql.keepsAnswering Library.Sound
      (left answer =>
        match answer with
          | Ok (Ok (Ok back)) => library.Passed left back
          | _ => Unit)
      library
      way
      (Sql.outcome (() => returned day id)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (loanById id).first.means way library with
      | None => (before, byComputing)
      | Some loan =>
        match has: (copyById loan.copy).first.means way.asked library with
          | None => (before, byComputing)
          | Some copy =>
            match wasOut: loan.returned with
              | Some _ => (before, byComputing)
              | None =>
                match ran: (giveBack id day).apply library with
                  | Err _ => (before, byComputing)
                  | Ok after =>
                    let (isLoan, its) := Loans.table.all.firstWhereIs .id id way library loan found
                    let (isCopy, itsCopy) := Copies.table.all.firstWhereIs .id loan.copy way.asked library copy has
                    let kept := giveBackSound _ _ library after before ran
                    let nobody := nobodyHasIt library after id day loan before isLoan its wasOut ran
                    match first: (queue copy.book).first.means way.asked.asked after with
                      | None =>
                        let noOne := nobodyWaits after copy.book way.asked.asked first
                        (
                          kept,
                          rewrite itsCopy then nobody,
                          copy,
                          isCopy,
                          byComputing,
                          rewrite <- backAlone library after id day ran then noOne
                        )
                      | Some next =>
                        match put: (keep next.id copy.id).apply after with
                          | Err _ => (before, byComputing)
                          | Ok left =>
                            let (there, isWaiting, isFirst) := firstWaits after copy.book way.asked.asked next first
                            (
                              keepingSound.keeps _ _ after left kept put,
                              rewrite itsCopy, keptAlone after left next.id copy.id put then nobody,
                              copy,
                              isCopy,
                              byComputing,
                              next,
                              rewrite <- backAlone library after id day ran then there,
                              isWaiting,
                              byComputing,
                              rewrite <- backAlone library after id day ran then isFirst,
                              isKept after left next copy.id there put
                            )
