-- What `ledger print` writes reads back as the same books.
namespace Ledger.Proofs
import Ledger (..)
import Std (Bool, Char, Date, Eq, List, Nat, Option, Parse, Set, Text, byDecision)

theorem rowOfAccount ∀ (account: Account): Row.read "account ${account.text}" = Ok (Declares account) :=
  rowOf _ _
    (runsRow []
      ([' '] ++ account.text.toList)
      "account"
      (Declares account)
      byComputing
      byComputing
      (runsDeclaration account))

theorem rowOfEntry ∀ (entry: Entry):
    Row.read "${entry.date.text} ${entry.description}" = Ok (Opens entry.date entry.description) :=
  rowOf _ _
    (runsRow []
      ([' '] ++ entry.description.toList)
      entry.date.text
      (Opens entry.date entry.description)
      byComputing
      (dateIsWord entry.date entry.dated)
      (runsOpening entry))

--| The line that `posting.text` writes, as the reader keeps it.
def asDraft (posting: Posting): Draft :=
  { account = posting.account, amount = Some { money = posting.amount, currency = posting.currency }, column = 3 }

theorem rowOfPosting ∀ (posting: Posting): Row.read posting.text = Ok (Posts (asDraft posting)) :=
  let amount: Amount := { money = posting.amount, currency = posting.currency }
  rowOf _ _
    (runsRow
      [' ', ' ']
      ([' ', ' '] ++ amount.text.toList)
      posting.account.text
      (Posts (asDraft posting))
      byComputing
      (accountIsWord posting.account)
      (runsDraft posting))

--| A reading with no mistakes so far.
def going (declared: Set Account) (current: Current) (entries: List Entry): Reading :=
  { declared, current, entries, problems = [] }

theorem postRead ∀ (declared: Set Account) (open: Unfinished) (entries: List Entry) (line: Nat) (posting: Posting)
    (known: posting.account ∈ declared):
    (going declared (Within open) entries).line line posting.text
      = going declared (Within { open | drafts = [asDraft posting, ..open.drafts] }) entries :=
  let reading := going declared (Within open) entries
  (Reading.line.eq.ok reading line posting.text (Posts (asDraft posting)) (rowOfPosting posting)).trans
    (Reading.take.eq5.ifFalse.ifTrue reading line (asDraft posting) byComputing known)

--| Reading an entry's postings adds them to it.
theorem postingsRead ∀ (postings: List Posting) (declared: Set Account) (open: Unfinished) (entries: List Entry)
    (line: Nat) (rest: List Text)
    (known: ∀ (posting ∈ postings) => posting.account ∈ declared):
    (going declared (Within open) entries).lines line (postings.map .text ++ rest)
      = (going declared (Within { open | drafts = (postings.map asDraft).reverseOnto open.drafts }) entries).lines
        (line + postings.length)
        rest :=
  match postings with
    | [] => byComputing
    | [first, ..more] =>
      let ih :=
        postingsRead more declared
          { open | drafts = [asDraft first, ..open.drafts] }
          entries
          (line + 1)
          rest
          (posting inside => known posting (Inr inside))
      let step := postRead declared open entries line first (known first (Inl byComputing))
      let count: line + 1 + more.length = line + (more.length + 1) := arithmetic
      calc (going declared (Within open) entries).lines line ([first, ..more].map .text ++ rest)
        _ = ((going declared (Within open) entries).line line first.text).lines (line + 1) (more.map .text ++ rest) :=
          byComputing
        _ = (going declared (Within { open | drafts = [asDraft first, ..open.drafts] }) entries).lines
            (line + 1)
            (more.map .text ++ rest) := rewrite step
        _ = _ := ih
        _ = _ := rewrite count

theorem draftsGiven ∀ (postings: List Posting): known (postings.map asDraft) = postings := match postings with
  | [] => byComputing
  | [first, ..more] => rewrite draftsGiven more

theorem draftsAmounts ∀ (postings: List Posting): (postings.map asDraft).count (.amount.isNone) = 0 :=
  match postings with
    | [] => byComputing
    | [first, ..more] => rewrite List.countCons, draftsAmounts more

theorem draftsFilled ∀ (postings all: List Posting): (postings.map asDraft).flatMap (filledWith all) = postings :=
  match postings with
    | [] => byComputing
    | [first, ..more] => rewrite draftsFilled more all

theorem entryFinishes ∀ (entry: Entry) (read: Unfinished)
    (date: read.date = entry.date)
    (description: read.description = entry.description)
    (drafts: read.drafts = (entry.postings.map asDraft).reverseOnto []):
    read.finish = Ok entry :=
  let order: read.drafts.reverse = entry.postings.map asDraft := rewrite drafts then List.reverseReverse _
  let filled: fill read.drafts.reverse = entry.postings := rewrite order then draftsFilled entry.postings _
  let found :=
    Unfinished.finish.eq.ifFalse.ifTrue.ifTrue.ifTrue read
      (rewrite order, draftsAmounts)
      (rewrite filled then entry.several)
      (rewrite filled then entry.balanced)
      (rewrite date, description then Both entry.dated entry.described)
  found.trans (Eq.cong Ok (Entry.ext _ entry date description filled))

theorem blankRow: Row.read "" = Ok Nothing := byComputing

theorem blankRead ∀ (reading: Reading) (line: Nat) (open: Unfinished) (entry: Entry)
    (within: reading.current = Within open)
    (finishes: open.finish = Ok entry):
    reading.line line "" = { reading | current = Between, entries = [entry, ..reading.entries] } :=
  (Reading.line.eq.ok reading line "" Nothing blankRow).trans
    (Reading.close.eq.within.ok reading open within entry finishes)

theorem entryLines ∀ (entry: Entry) (rest: List Text):
    entry.lines ++ rest = ["${entry.date.text} ${entry.description}", ..entry.postings.map .text ++ ["", ..rest]] :=
  Eq.cong
    (tail => ["${entry.date.text} ${entry.description}", ..tail])
    (List.appendAssoc (entry.postings.map .text) [""] rest)

theorem entryRead ∀ (entry: Entry) (declared: Set Account) (entries: List Entry) (line: Nat) (rest: List Text)
    (known: ∀ (posting ∈ entry.postings) => posting.account ∈ declared):
    (going declared Between entries).lines line (entry.lines ++ rest)
      = (going declared Between [entry, ..entries]).lines (line + 1 + entry.postings.length + 1) rest :=
  let open: Unfinished := { line, date = entry.date, description = entry.description, drafts = [] }
  let filled: Unfinished := { open | drafts = (entry.postings.map asDraft).reverseOnto [] }
  let opening: (going declared Between entries).line line "${entry.date.text} ${entry.description}"
    = going declared (Within open) entries :=
    (Reading.line.eq.ok
      (going declared Between entries)
      line
      "${entry.date.text} ${entry.description}"
      (Opens entry.date entry.description)
      (rowOfEntry entry))
  let closing: ∀ (at: Nat) => (going declared (Within filled) entries).line at ""
    = going declared Between [entry, ..entries] :=
    at => blankRead _ at filled entry byComputing (entryFinishes entry filled byComputing byComputing byComputing)
  let middle := postingsRead entry.postings declared open entries (line + 1) (["", ..rest]) known
  calc (going declared Between entries).lines line (entry.lines ++ rest)
    _ = ((going declared Between entries).line line "${entry.date.text} ${entry.description}").lines
        (line + 1)
        (entry.postings.map .text ++ ["", ..rest]) :=
      Eq.cong ((going declared Between entries).lines line) (entryLines entry rest)
    _ = (going declared (Within open) entries).lines (line + 1) (entry.postings.map .text ++ ["", ..rest]) :=
      rewrite opening
    _ = (going declared (Within filled) entries).lines (line + 1 + entry.postings.length) ["", ..rest] := middle
    _ = ((going declared (Within filled) entries).line (line + 1 + entry.postings.length) "").lines
        (line + 1 + entry.postings.length + 1)
        rest := byComputing
    _ = _ := rewrite closing (line + 1 + entry.postings.length)

theorem entriesRead ∀ (more: List Entry) (declared: Set Account) (entries: List Entry) (line: Nat)
    (known: ∀ (entry ∈ more) => ∀ (posting ∈ entry.postings) => posting.account ∈ declared):
    (going declared Between entries).lines line (more.flatMap .lines)
      = going declared Between (more.reverseOnto entries) :=
  match more with
    | [] => byComputing
    | [first, ..others] =>
      let ih := entriesRead others declared [first, ..entries] (line + 1 + first.postings.length + 1) (entry inside =>
        known entry (Inr inside))
      let step := entryRead first declared entries line (others.flatMap .lines) (known first (Inl byComputing))
      calc (going declared Between entries).lines line ([first, ..others].flatMap .lines)
        _ = (going declared Between entries).lines line (first.lines ++ others.flatMap .lines) := byComputing
        _ = _ := step
        _ = _ := ih

theorem declarationRead ∀ (account: Account) (declared: Set Account) (line: Nat):
    (going declared Between []).line line "account ${account.text}" = going (declared.insert account) Between [] :=
  rewrite Reading.line.eq.ok _ _ _ _ (rowOfAccount _)

theorem declarationsRead ∀ (accounts: List Account) (declared: Set Account) (line: Nat) (rest: List Text):
    (going declared Between []).lines line (accounts.map (account => "account ${account.text}") ++ rest)
      = (going (accounts.foldLeft declared (set account => set.insert account)) Between []).lines
        (line + accounts.length)
        rest :=
  match accounts with
    | [] => byComputing
    | [first, ..more] =>
      let ih := declarationsRead more (declared.insert first) (line + 1) rest
      let count: line + 1 + more.length = line + (more.length + 1) := arithmetic
      calc (going declared Between []).lines line ([first, ..more].map (account => "account ${account.text}") ++ rest)
        _ = ((going declared Between []).line line "account ${first.text}").lines
            (line + 1)
            (more.map (account => "account ${account.text}") ++ rest) := byComputing
        _ = (going (declared.insert first) Between []).lines
            (line + 1)
            (more.map (account => "account ${account.text}") ++ rest) := rewrite declarationRead
        _ = _ := ih
        _ = _ := rewrite count

theorem insertedMember ∀ (accounts: List Account) (start: Set Account) (account: Account):
    account ∈ accounts.foldLeft start (set account => set.insert account) ↔ account ∈ start ∨ account ∈ accounts :=
  match accounts with
    | [] => {
      forward = Inl,
      backward = match
        | Inl there => there
        | Inr none => byFacts
    }
    | [first, ..more] =>
      let ih := insertedMember more (start.insert first) account
      let step := Set.containsInsertIff start first account
      {
        forward = inside =>
          match ih.forward inside with
            | Inl here =>
              match step.forward here with
                | Inl same => Inr (Inl same.flipped)
                | Inr there => Inl there
            | Inr later => Inr (Inr later),
        backward = either =>
          match either with
            | Inl there => ih.backward (Inl (step.backward (Inr there)))
            | Inr (Inl same) => ih.backward (Inl (step.backward (Inl same.flipped)))
            | Inr (Inr later) => ih.backward (Inr later)
      }

theorem declaredAgain ∀ (declared: Set Account):
    (declared.toList.sortOn (.path.reverse)).foldLeft Set.empty (set account => set.insert account) = declared :=
  Set.extIff _ _ (account =>
    let inserted := insertedMember (declared.toList.sortOn (.path.reverse)) Set.empty account
    let sorted := List.memSortOn account declared.toList (.path.reverse)
    let listed := Set.memToList declared account
    {
      forward = inside =>
        match inserted.forward inside with
          | Inl none => byFacts
          | Inr there => listed.forward (sorted.forward there),
      backward = inside => inserted.backward (Inr (sorted.backward (listed.backward inside)))
    })

--| (e), for the lines of the file: what `ledger print` writes reads as the same
--| accounts and entries, with no mistakes.
theorem printedReads ∀ (declared: Set Account) (entries: List Entry)
    (known: ∀ (entry ∈ entries) => ∀ (posting ∈ entry.postings) => posting.account ∈ declared):
    (Reading.start Set.empty).lines 1 (printed declared.toList entries) = going declared Between entries.reverse :=
  let accounts := declared.toList.sortOn (.path.reverse)
  let start := declarationsRead accounts Set.empty 1 ["", ..entries.flatMap .lines]
  let again := declaredAgain declared
  let blank: ∀ (line: Nat) => (going declared Between []).line line "" = going declared Between [] := line =>
    Reading.line.eq.ok (going declared Between []) line "" Nothing blankRow
  let rest := entriesRead entries declared [] (1 + accounts.length + 1) known
  calc (Reading.start Set.empty).lines 1 (printed declared.toList entries)
    _ = (going Set.empty Between []).lines 1
        (accounts.map (account => "account ${account.text}") ++ ["", ..entries.flatMap .lines]) := byComputing
    _ = (going (accounts.foldLeft Set.empty (set account => set.insert account)) Between []).lines
        (1 + accounts.length)
        ["", ..entries.flatMap .lines] := start
    _ = (going declared Between []).lines (1 + accounts.length) ["", ..entries.flatMap .lines] := rewrite again
    _ = ((going declared Between []).line (1 + accounts.length) "").lines
        (1 + accounts.length + 1)
        (entries.flatMap .lines) := byComputing
    _ = (going declared Between []).lines (1 + accounts.length + 1) (entries.flatMap .lines) := rewrite blank
    _ = going declared Between (entries.reverseOnto []) := rest
    _ = _ := byComputing

--| Every account that has been read about so far is declared.
type AllDeclared (reading: Reading): Prop = {
  entries: ∀ (entry ∈ reading.entries) => ∀ (posting ∈ entry.postings) => posting.account ∈ reading.declared,
  drafts: ∀ (open: Unfinished) => reading.current = Within open
    → ∀ (draft ∈ open.drafts) => draft.account ∈ reading.declared
}

theorem fillAccounts ∀ (drafts: List Draft) (posting: Posting)
    (inside: posting ∈ fill drafts):
    ∃ (draft ∈ drafts) => draft.account = posting.account :=
  match List.memFlatMap.forward inside with
    | (draft, listed, made) =>
      match amount: draft.amount with
        | Some _ => (
          draft,
          listed,
          match made with
            | Inl same => rewrite <- same
            | Inr none => byFacts
        )
        | None => (draft, listed, match List.memMapElim _ _ _ made with | (_, _, same) => rewrite <- same)

def Finished (postings: List Posting): Result Entry Text → Prop
  | Ok entry => entry.postings = postings
  | Err _ => True

theorem finished ∀ (open: Unfinished): Finished (fill open.drafts.reverse) open.finish :=
  match many: open.drafts.reverse.count (.amount.isNone) > 1 with
    | True => rewrite Unfinished.finish.eq.ifTrue open many then byComputing
    | False =>
      if several: 2 ≤ (fill open.drafts.reverse).length then
        match balanced: isBalanced (fill open.drafts.reverse) with
          | True =>
            if written: Date.read open.date.text = Some open.date ∧ isDescription open.description then
              rewrite Unfinished.finish.eq.ifFalse.ifTrue.ifTrue.ifTrue open many several balanced written then
                byComputing
            else
              rewrite Unfinished.finish.eq.ifFalse.ifTrue.ifTrue.ifFalse open many several balanced written then
                byComputing
          | False => rewrite Unfinished.finish.eq.ifFalse.ifTrue.ifFalse open many several balanced then byComputing
      else rewrite Unfinished.finish.eq.ifFalse.ifFalse open many several then byComputing

theorem finishedOk ∀ (result: Result Entry Text) (postings: List Posting)
    (so: Finished postings result) (entry: Entry)
    (same: result = Ok entry):
    entry.postings = postings :=
  rewrite same at so then so

theorem finishPostings ∀ (open: Unfinished) (entry: Entry)
    (finishes: open.finish = Ok entry):
    entry.postings = fill open.drafts.reverse :=
  finishedOk open.finish _ (finished open) entry finishes

theorem closeKeeps ∀ (reading: Reading) (so: AllDeclared reading): AllDeclared reading.close :=
  match current: reading.current with
    | Between | Spoiled => { entries = so.entries, drafts = byFacts }
    | Within open =>
      match done: open.finish with
        | Err message => { entries = so.entries, drafts = byFacts }
        | Ok entry => {
          entries = entry1 inside posting listed =>
            match inside with
              | Inl same =>
                let made: posting ∈ fill open.drafts.reverse :=
                  rewrite <- finishPostings open entry done, same then listed
                match fillAccounts open.drafts.reverse posting made with
                  | (draft, drafted, account) =>
                    rewrite <- account then
                      so.drafts open current draft ((List.memReverse draft open.drafts).forward drafted)
              | Inr before => so.entries entry1 before posting listed,
          drafts = byFacts
        }

theorem closedIsNotWithin ∀ (reading: Reading) (open: Unfinished): reading.close.current ≠ Within open :=
  match reading.current with
    | Between | Spoiled => byFacts
    | Within entry =>
      match entry.finish with
        | Ok _ => byFacts
        | Err _ => byFacts

def draftsOf: Current → List Draft
  | Between | Spoiled => []
  | Within open => open.drafts

theorem postKeeps ∀ (reading: Reading) (line: Nat) (draft: Draft)
    (so: AllDeclared reading):
    AllDeclared (reading.take line (Posts draft)) :=
  match between: reading.current == Between with
    | True => { entries = so.entries, drafts = so.drafts }
    | False =>
      match known: reading.declared.contains draft.account with
        | False => { entries = so.entries, drafts = byFacts }
        | True =>
          match current: reading.current with
            | Between | Spoiled => { entries = so.entries, drafts = byFacts }
            | Within open => {
              entries = so.entries,
              drafts = open1 same draft1 inside =>
                let drafts: open1.drafts = [draft, ..open.drafts] := Eq.cong draftsOf same.flipped
                rewrite drafts at inside then
                  match inside with
                    | Inl here => rewrite <- here then known
                    | Inr older => so.drafts open current draft1 older
            }

theorem takeKeeps ∀ (reading: Reading) (line: Nat) (row: Row)
    (so: AllDeclared reading):
    AllDeclared (reading.take line row) :=
  let closed := closeKeeps reading so
  match row with
    | Comment => so
    | Nothing => closed
    | Declares account => {
      entries = entry inside posting listed =>
        (Set.containsInsertIff _ account posting.account).backward (Inr (closed.entries entry inside posting listed)),
      drafts = open within => (closedIsNotWithin reading open within).impossible
    }
    | Opens date description => { entries = closed.entries, drafts = byFacts }
    | Posts draft => postKeeps reading line draft so

theorem lineKeeps ∀ (reading: Reading) (line: Nat) (text: Text)
    (so: AllDeclared reading):
    AllDeclared (reading.line line text) :=
  match read: Row.read text with
    | Ok row => takeKeeps reading line row so
    | Err (column, message) =>
      match text.startsWith " " || text.startsWith "\t" with
        | True => { entries = so.entries, drafts = byFacts }
        | False => { entries = (closeKeeps reading so).entries, drafts = byFacts }

theorem linesKeep ∀ (lines: List Text) (reading: Reading) (next: Nat)
    (so: AllDeclared reading):
    AllDeclared (reading.lines next lines) :=
  match lines with
    | [] => closeKeeps reading so
    | [text, ..rest] => linesKeep rest (reading.line next text) (next + 1) (lineKeeps reading next text so)

--| The books keep it from file to file.
type BooksDeclared (books: Books): Prop = {
  entries: ∀ (entry ∈ books.entries) => ∀ (posting ∈ entry.postings) => posting.account ∈ books.declared
}

theorem closeDeclares ∀ (reading: Reading) (account: Account)
    (declared: account ∈ reading.declared):
    account ∈ reading.close.declared :=
  match reading.current with
    | Between | Spoiled => declared
    | Within entry =>
      match entry.finish with
        | Ok _ => declared
        | Err _ => declared

theorem lineDeclares ∀ (reading: Reading) (line: Nat) (text: Text) (account: Account)
    (declared: account ∈ reading.declared):
    account ∈ (reading.line line text).declared :=
  match Row.read text with
    | Err (column, message) =>
      match text.startsWith " " || text.startsWith "\t" with
        | True => declared
        | False => closeDeclares reading account declared
    | Ok row =>
      match row with
        | Comment => declared
        | Nothing => closeDeclares reading account declared
        | Opens _ _ => closeDeclares reading account declared
        | Declares new => (Set.containsInsertIff _ new account).backward (Inr (closeDeclares reading account declared))
        | Posts draft =>
          match between: reading.current == Between with
            | True => declared
            | False =>
              match known: reading.declared.contains draft.account with
                | False => declared
                | True =>
                  match reading.current with
                    | Between | Spoiled | Within _ => declared

theorem linesDeclare ∀ (lines: List Text) (reading: Reading) (next: Nat) (account: Account)
    (declared: account ∈ reading.declared):
    account ∈ (reading.lines next lines).declared :=
  match lines with
    | [] => closeDeclares reading account declared
    | [text, ..rest] =>
      linesDeclare rest (reading.line next text) (next + 1) account (lineDeclares reading next text account declared)

theorem addKeeps ∀ (books: Books) (file text: Text) (so: BooksDeclared books): BooksDeclared (books.add file text) :=
  let start := Reading.start books.declared
  let read := linesKeep text.lines start 1 { entries = byFacts, drafts = byFacts }
  {
    entries = entry inside posting listed =>
      match List.memAppendElim entry books.entries _ inside with
        | Inl before => linesDeclare text.lines start 1 posting.account (so.entries entry before posting listed)
        | Inr new => read.entries entry ((List.memReverse entry _).forward new) posting listed
  }

theorem filesKeep ∀ (files: List (Text, Text)) (books: Books)
    (so: BooksDeclared books):
    BooksDeclared (files.foldLeft books (books (file, text) => books.add file text)) :=
  match files with
    | [] => so
    | [(file, text), ..rest] => filesKeep rest (books.add file text) (addKeeps books file text so)

--| What the reader accepts uses declared accounts only.
theorem accountsDeclared ∀ (files: List (Text, Text)): BooksDeclared (booksOf files) :=
  filesKeep files Books.empty { entries = byFacts }

--| (e): reading the lines that `ledger print` writes for the books of some files
--| gives the same accounts and entries, and no mistakes.
theorem printedBooksRead ∀ (files: List (Text, Text)):
    let books := booksOf files
    (Reading.start Set.empty).lines 1 (printed books.declared.toList books.entries)
      = going books.declared Between books.entries.reverse :=
  printedReads (booksOf files).declared (booksOf files).entries (accountsDeclared files).entries
