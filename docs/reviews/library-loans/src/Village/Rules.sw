namespace Village

import Std (Exists, Fail, Http, List, Sql, Throw)
import Std.Http (ApiError)

--| The open loans of a book, in the model.
def Library.openLoans (library: Library) (book: Nat): List Loan :=
  library.loans.filter (loan => loan.book == book && loan.isOpen)

--| No book is on two open loans at once.
def Library.OneLoanEach (library: Library): Prop := ∀ (book: Nat) => (library.openLoans book).length ≤ 1

--| The query for a book's open loans finds the book's open loans.
theorem openOfMeans ∀ (loans: List Loan) (book: Nat):
    (loans.filter (Sql.Condition.holds (Loans.book.is book))).filter (Sql.Condition.holds Loans.returned.isNull)
      = loans.filter (loan => loan.book == book && loan.isOpen) :=
  match loans with
    | [] => byComputing
    | [loan, ..rest] => rewrite <- openOfMeans rest book then cases

--| A book whose open loans the query finds none of has none.
theorem noOpenLoans ∀ (library: Library) (book: Nat)
    (none: ((openOf book).rows library).isEmpty = True):
    library.openLoans book = [] :=
  rewrite openOfMeans library.loans book at none then cases

--| One more loan, of a book with no open loan, puts no book on two.
theorem oneMoreLoan ∀ (library: Library) (new: Loan) (book: Nat) (before: library.OneLoanEach)
    (free: library.openLoans new.book = []):
    ({ library | loans = [new, ..library.loans] }.openLoans book).length ≤ 1 :=
  if same: new.book = book then rewrite <- same then (rewrite free then cases) else cases then before book

--| A loan as a return on the day `today` of the loan `loan` leaves it.
def returning (loan today: Nat) (row: Loan): Loan :=
  if (stillOut loan).holds row then { row | returned = Some today } else row

--| Changing each item so that it passes a test only if it did before
--| leaves no more that pass.
theorem filterAfterMapShrinks ∀ [a: Type] (change: a → a) (passes: a → Bool) (xs: List a)
    (weaker: ∀ (x: a) => passes (change x) = True → passes x = True):
    ((xs.map change).filter passes).length ≤ (xs.filter passes).length :=
  match xs with
    | [] => byComputing
    | [head, ..rest] =>
      let fewer := filterAfterMapShrinks change passes rest weaker
      match after: passes (change head) with
        | True => rewrite weaker head after then arithmetic
        | False =>
          match passes head with
            | True => arithmetic
            | False => fewer

--| A return opens no loan: a book's open loans are no more than before.
theorem returningShrinks ∀ (loans: List Loan) (loan today book: Nat):
    ((loans.map (returning loan today)).filter (row => row.book == book && row.isOpen)).length
      ≤ (loans.filter (row => row.book == book && row.isOpen)).length :=
  filterAfterMapShrinks (returning loan today) (row => row.book == book && row.isOpen) loans (row => cases)

--| Rule 2: every loan that had come back is still in `after`, as it was.
def Library.KeepsHistory (before after: Library): Prop :=
  ∀ (loan ∈ before.loans) => loan.returned.isSome = True → loan ∈ after.loans

--| A return leaves a loan that had come back as it was.
theorem returnedStays ∀ (loan today: Nat) (row: Loan)
    (back: row.returned.isSome = True):
    returning loan today row = row :=
  cases

--| What one request may do to the library: nothing; add a loan of a
--| book that had no open loan; mark one loan returned; or something that
--| leaves the loans alone.
def Library.Step (before after: Library): Prop :=
  after = before
    ∨ (∃ (new: Loan) => ((openOf new.book).rows before).isEmpty = True
      ∧ after = { before | loans = [new, ..before.loans] })
    ∨ (∃ (loan: Nat) => ∃ (today: Nat) => after = { before | loans = before.loans.map (returning loan today) })
    ∨ after.loans = before.loans

--| Every request is one step, whatever is asked, on whatever day, and
--| whichever way the model answers. Proof idea: `Http.Routes.everyRespond`
--| over the routes inside `respond`; in each writing route, a `match` on
--| each thing its handler decides (what its reads found, whether its write
--| was saved), with the library's `insertSaved` or `setSaved` where it was.
theorem respondSteps ∀ (library: Library) (way: Sql.Way) (today: Nat) (request: Http.Request):
    library.Step (Sql.onModel library way (() => Http.answer (respond today) request)).fst :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, Sql Library} Http.Response := () => answer ()
      library.Step (Sql.onModel library way (() => Http.answer (_ => service ()) request)).fst)
    (Inl byComputing)
    (allowed => Inl byComputing)
    (
      Http.Route.onKeeps _ _ _ _ _
        (new =>
          cases way then match saved: (Readers.table.insert {
                id = nextNumber (way.arrange ((Readers.table.all |> .total Readers.id.expr.greatest).rows library)),
                name = new.name
              }).apply library with
            | Err clash => cases clash then Inl byComputing
            | Ok after => Inr (Inr (Inr (rewrite (Sql.Table.insertSaved Readers.table library after _ saved).left))))
        (error bad => Inl byComputing),
      Http.Route.onKeeps _ _ _ _ _
        (new =>
          cases way then match ((Books.table.all |> .where (Books.id.is new.book.toNat)).rows library).isEmpty with
            | True => Inl byComputing
            | False =>
              match ((Readers.table.all |> .where (Readers.id.is new.reader.toNat)).rows library).isEmpty with
                | True => Inl byComputing
                | False =>
                  match shelved: ((openOf new.book.toNat).rows library).isEmpty with
                    | False => Inl byComputing
                    | True =>
                      let lent: Loan := {
                        id = nextNumber (way.arrange ((Loans.table.all |> .total Loans.id.expr.greatest).rows library)),
                        book = new.book.toNat,
                        reader = new.reader.toNat,
                        lent = today,
                        due = today + loanDays,
                        returned = None
                      }
                      match saved: (Loans.table.insert lent).apply library with
                        | Err clash => Inl byComputing
                        | Ok after =>
                          Inr
                            (Inl
                              (Witness lent
                                (Both shelved (Sql.Table.insertSaved Loans.table library after lent saved).left))))
        (error bad => Inl byComputing),
      Http.Route.onKeeps _ _ _ _ _
        (loan =>
          cases way then match ((Loans.table.all |> .where (stillOut loan)).rows library).isEmpty with
            | True => Inl byComputing
            | False =>
              match saved: (Loans.table.set [Loans.returned.to (Some today)] (stillOut loan)).apply library with
                | Err clash => Inl byComputing
                | Ok after =>
                  Inr
                    (Inr
                      (Inl
                        (Witness loan (Witness today (Sql.Table.setSaved Loans.table library after _ _ saved).left)))))
        (error bad => Inl byComputing),
      Http.Route.onKeeps _ _ _ _ _ (reader => Inl byComputing) (error bad => Inl byComputing),
      Http.Route.fixedKeeps _ _ _ _ _ (Inl byComputing),
      ()
    )

--| Rule 1 holds across a step.
theorem Library.Step.keepsOneLoanEach ∀ (before after: Library) (step: before.Step after) (apart: before.OneLoanEach):
    after.OneLoanEach :=
  match step with
    | Inl same => rewrite same then apart
    | Inr (Inl lent) => Exists.elim lent (new added =>
      rewrite added.right then book => oneMoreLoan before new book apart (noOpenLoans before new.book added.left))
    | Inr (Inr (Inl returned)) => Exists.elim returned (loan onDay =>
      Exists.elim onDay (today changed =>
        rewrite changed then
          book =>
            let fewer := returningShrinks before.loans loan today book
            let one := apart book
            arithmetic))
    | Inr (Inr (Inr same)) => book => rewrite same then apart book

--| Rule 2 holds across a step.
theorem Library.Step.keepsHistory ∀ (before after: Library) (step: before.Step after): before.KeepsHistory after :=
  match step with
    | Inl same => rewrite same then (row member back => member)
    | Inr (Inl lent) => Exists.elim lent (new added => rewrite added.right then (row member back => Inr member))
    | Inr (Inr (Inl returned)) => Exists.elim returned (loan onDay =>
      Exists.elim onDay (today changed =>
        rewrite changed then
          (row member back =>
            rewrite <- returnedStays loan today row back then
              List.memMap before.loans row member (returning loan today))))
    | Inr (Inr (Inr same)) => rewrite same then (row member back => member)

--| Rule 1, of the service: whatever is asked, on whatever day, if no
--| book was on two open loans then none is afterwards.
theorem respondKeepsOneLoanEach ∀ (library: Library) (way: Sql.Way) (today: Nat)
    (request: Http.Request) (before: library.OneLoanEach):
    (Sql.onModel library way (() => Http.answer (respond today) request)).fst.OneLoanEach :=
  Library.Step.keepsOneLoanEach library _ (respondSteps library way today request) before

--| Rule 2, of the service: whatever is asked, on whatever day, every
--| loan that had come back is still there afterwards, as it was.
theorem respondKeepsHistory ∀ (library: Library) (way: Sql.Way) (today: Nat) (request: Http.Request):
    library.KeepsHistory (Sql.onModel library way (() => Http.answer (respond today) request)).fst :=
  Library.Step.keepsHistory library _ (respondSteps library way today request)

--| What the overdue list says of a loan and its reader.
def Loan.listed (loan: Loan) (reader: Reader): Overdue :=
  { loan = loan.id, book = loan.book, reader = reader.name, due = loan.due }

theorem openMeans ∀ (loan: Loan) (holds: Loans.returned.isNull.holds loan = True): loan.returned = None := cases

theorem lateMeans ∀ (loan: Loan) (today: Nat)
    (holds: (Loans.due.atLeast today).not.holds loan = True):
    loan.due < today :=
  cases

theorem borrowerMeans ∀ (loan: Loan) (reader: Reader)
    (holds: Library.borrower.toTarget.matches loan reader = True):
    reader.id = loan.reader :=
  cases

--| The open loans due before `today`: the overdue list's left side.
def lateLoans (today: Nat): Sql.Query Library Loan :=
  Loans.table.all |> .where Loans.returned.isNull |> .where (Loans.due.atLeast today).not

--| Rule 3, only: whatever a database may answer the overdue list with,
--| each line is an open loan due before today, with its reader's name.
theorem overdueOnly ∀ (library: Library) (today: Nat) (answer: List Overdue)
    (allowed: (overdue today).Allows library answer) (line: Overdue)
    (given: line ∈ answer):
    ∃ (loan ∈ library.loans) => ∃ (reader ∈ library.readers) => loan.returned = None
      ∧ loan.due < today
      ∧ reader.id = loan.reader
      ∧ line = loan.listed reader :=
  Exists.elim (Sql.Ordered.allowedFrom (overdue today) library answer allowed line given) (pair found =>
    let joined :=
      Sql.Query.joinSound (lateLoans today) Readers.table.all Library.borrower.toTarget library pair found.left
    let late :=
      Sql.Query.whereSound
        (Loans.table.all |> .where Loans.returned.isNull)
        (Loans.due.atLeast today).not
        library
        pair.left
        joined.left
    let open := Sql.Query.whereSound Loans.table.all Loans.returned.isNull library pair.left late.left
    Witness pair.left
      (Both open.left
        (Witness pair.right
          (Both joined.right.left
            (Both
              (openMeans pair.left open.right)
              (Both
                (lateMeans pair.left today late.right)
                (Both (borrowerMeans pair.left pair.right joined.right.right) found.right.flipped)))))))

theorem openHolds ∀ (loan: Loan) (out: loan.returned = None): Loans.returned.isNull.holds loan = True := cases

theorem lateHolds ∀ (loan: Loan) (today: Nat)
    (late: loan.due < today):
    (Loans.due.atLeast today).not.holds loan = True :=
  cases

theorem borrowerHolds ∀ (loan: Loan) (reader: Reader)
    (borrowed: reader.id = loan.reader):
    Library.borrower.toTarget.matches loan reader = True :=
  cases

--| Rule 3, all: whatever a database may answer the overdue list with,
--| every open loan due before today is on it, with its reader's name.
theorem overdueAll ∀ (library: Library) (today: Nat) (answer: List Overdue)
    (allowed: (overdue today).Allows library answer) (loan: Loan)
    (lent: loan ∈ library.loans)
    (out: loan.returned = None)
    (late: loan.due < today) (reader: Reader)
    (known: reader ∈ library.readers)
    (borrowed: reader.id = loan.reader):
    loan.listed reader ∈ answer :=
  Exists.elim allowed (whole fact =>
    let inLate: loan ∈ (lateLoans today).rows library :=
      List.memFilterIntro
        (library.loans.filter (Sql.Condition.holds Loans.returned.isNull))
        (Sql.Condition.holds (Loans.due.atLeast today).not)
        (List.memFilterIntro library.loans (Sql.Condition.holds Loans.returned.isNull) lent (openHolds loan out))
        (lateHolds loan today late)
    let joined :=
      Sql.Query.joinFinds
        (lateLoans today)
        Readers.table.all
        Library.borrower.toTarget
        library
        loan
        reader
        inLate
        known
        (borrowerHolds loan reader borrowed)
    let inWhole := List.memPerm _ whole (List.permSym whole _ fact.left.left) { left = loan, right = reader } joined
    rewrite fact.right then List.memMap whole { left = loan, right = reader } inWhole (overdue today).shown)

--| A sorted list mapped by a function that carries the order over is
--| sorted.
theorem sortedMap ∀ [a b: Type] (le: a → a → Bool) (after: b → b → Bool) (change: a → b) (xs: List a)
    (carries: ∀ (x y: a) => le x y = True → after (change x) (change y) = True)
    (sorted: List.Sorted le xs):
    List.Sorted after (xs.map change) :=
  match xs with
    | [] => byComputing
    | [x] => Both byComputing byComputing
    | [x, y, ..more] => Both (carries x y sorted.left) (sortedMap le after change [y, ..more] carries sorted.right)

--| Rule 3, oldest first: whatever a database may answer the overdue
--| list with, each line was due no later than the next.
theorem overdueOldestFirst ∀ (library: Library) (today: Nat)
    (answer: List Overdue) (allowed: (overdue today).Allows library answer):
    List.Sorted (first second => first.due ≤ second.due) answer :=
  Exists.elim (Sql.Ordered.allowedSorted (overdue today) library answer byComputing allowed) (whole fact =>
    rewrite fact.right then
      sortedMap
        (overdue today).inOrder
        (first second => first.due ≤ second.due)
        (overdue today).shown
        whole
        (x y inOrder => cases)
        fact.left)

--| Rule 3, of the request: on the model the overdue list is read, the
--| library is left as it was, and the answer is one a database may give,
--| so the three theorems above are about it.
theorem overdueOnModel ∀ (library: Library) (way: Sql.Way) (today: Nat):
    ∃ (answer: List Overdue) => Sql.onModel library way (() => Fail.toResult (() => (overdue today).fetch))
      = (library, Ok answer)
      ∧ (overdue today).Allows library answer :=
  Witness
    ((overdue today).reading.means way library)
    (Both (Sql.fetchOnModel (overdue today).reading way library) (Sql.Ordered.fetchAllowed (overdue today) way library))
