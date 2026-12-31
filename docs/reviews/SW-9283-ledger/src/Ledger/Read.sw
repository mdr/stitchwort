-- Reading ledger files, telling every mistake with its place.
namespace Ledger
import Std (Char, Date, List, Option, Parse, Result, Set, Text)

--| A posting as written: `None` for an amount left out. `column` is where the account starts.
type Draft = { account: Account, amount: Option Amount, column: Nat }

--| What one line of a file says.
type Row =
  | Nothing
  | Comment
  | Declares (account: Account)
  | Opens (date: Date) (description: Text)
  | Posts (draft: Draft)

type Problem = { file: Text, line: Nat, column: Nat, message: Text }

def Problem.text (problem: Problem): Text := "${problem.file}:${problem.line}:${problem.column}: ${problem.message}"

def isBlank (c: Char): Bool := c == ' ' || c == '\t'

--| A word that `read` understands, or a failure at the word's start.
def word (what: Text) (read: Text → Option a): {Parse Char} a :=
  let start := Parse.mark()
  let text := Parse.takeWhile1 what (c => !c.isWhitespace)
  match read text with
    | Some value => value
    | None =>
      Parse.reset start
      Parse.fail "expected ${what}, got '${text}'"

def account(): {Parse Char} Account := word "an account such as assets:bank" Account.read

--| The first word of a line that isn't indented: `None` is the word `account`.
def startOfLine (text: Text): Option (Option Date) := if text == "account" then Some None else (Date.read text).map Some

def described (start: Parse.Mark Char) (text: Text): {Parse Char} Text :=
  if isDescription text then text
  else
    Parse.reset start
    Parse.fail "expected a description"

def description(): {Parse Char} Text :=
  let _ := Parse.takeWhile1 "a description" isBlank
  let start := Parse.mark()
  described start (Text.fromList (Parse.span (_ => True))).trim

--| A line that isn't indented.
def heading(): {Parse Char} Row := match word "a date such as 2026-12-31 or `account`" startOfLine with
  | None =>
    Parse.spaces1()
    let named := account()
    Parse.spaces()
    Declares named
  | Some date => Opens date description()

--| What follows a money amount: a currency, or the end of the line.
def currency(): {Parse Char} Currency := match Parse.peek() with
  | None => Currency.none
  | Some _ =>
    let read := word "a currency such as GBP" Currency.read
    Parse.spaces()
    read

--| What follows an account: an amount, or the end of the line.
def amount(): {Parse Char} Option Amount := match Parse.peek() with
  | None => None
  | Some _ =>
    let money := word "an amount such as 120.00" Money.read
    Parse.spaces()
    Some { money, currency = currency() }

def draft (column: Nat): {Parse Char} Row :=
  let named := account()
  Parse.spaces()
  Posts { account = named, amount = amount(), column }

def row(): {Parse Char} Row :=
  let indent := Parse.takeWhile isBlank
  match Parse.peek() with
    | None => Nothing
    | Some first =>
      if first == ';' then
        let _ := Parse.span (_ => True)
        Comment
      else if indent == "" then heading()
      else draft (indent.length + 1)

def Row.read (line: Text): Result Row (Nat, Text) := (Parse.whole line.toList row).mapError (failure =>
  (failure.offset + 1, failure.describe line.toList "the end of the line" "a line break"))

def known (drafts: List Draft): List Posting := drafts.filterMap (draft =>
  draft.amount.map (amount => { account = draft.account, amount = amount.money, currency = amount.currency }))

--| The postings of an entry. A line without an amount stands for one posting in
--| each of the entry's currencies, of what makes that currency balance.
def fill (drafts: List Draft): List Posting :=
  let given := known drafts
  drafts.flatMap (draft =>
    match draft.amount with
      | Some amount => [{ account = draft.account, amount = amount.money, currency = amount.currency }]
      | None =>
        currenciesOf given |> .map (currency => { account = draft.account, amount = -total given currency, currency }))

def imbalance (postings: List Posting): Text :=
  let left := currenciesOf postings |> .filter (currency => total postings currency != Money 0)
  left.map (currency => { money = total postings currency, currency }.text) |> .joinWith " and "

--| An entry whose postings are still being read, newest first.
type Unfinished = {
  line: Nat,
  date: Date,
  description: Text,
  drafts: List Draft
}

--| The entry, or what is wrong with it as a whole.
def Unfinished.finish (entry: Unfinished): Result Entry Text :=
  let drafts := entry.drafts.reverse
  let postings := fill drafts
  if drafts.count (.amount.isNone) > 1 then
    Err "expected at most one amount left out, found ${drafts.count (.amount.isNone)}"
  else if several: 2 ≤ postings.length then
    if balanced: isBalanced postings then
      if written: Date.read entry.date.text = Some entry.date ∧ isDescription entry.description then
        Ok {
          date = entry.date,
          description = entry.description,
          postings,
          dated = written.left,
          described = written.right,
          several,
          balanced
        }
      else Err "expected a date and a description that can be written"
    else Err "expected an entry that balances, found one that sums to ${imbalance postings}"
  else Err "expected two or more lines of account and amount, found ${postings.length}"

--| What an indented line belongs to. `Spoiled` is an entry with a mistake in one
--| of its lines, which has been told: it isn't checked as a whole.
type Current = | Between | Within (entry: Unfinished) | Spoiled

--| Where the reading of a file has got to; the lists have the newest first.
type Reading = {
  declared: Set Account,
  current: Current,
  entries: List Entry,
  problems: List (Nat, Nat, Text)
}

def Reading.start (declared: Set Account): Reading := { declared, current = Between, entries = [], problems = [] }

def Reading.tell (reading: Reading) (line column: Nat) (message: Text): Reading :=
  { reading | problems = [(line, column, message), ..reading.problems] }

--| Ends the entry being read, if there is one.
def Reading.close (reading: Reading): Reading := match reading.current with
  | Between | Spoiled => { reading | current = Between }
  | Within entry =>
    match entry.finish with
      | Ok done => { reading | current = Between, entries = [done, ..reading.entries] }
      | Err message => { reading | current = Between }.tell entry.line 1 message

def Reading.post (reading: Reading) (draft: Draft): Reading := match reading.current with
  | Within entry => { reading | current = Within { entry | drafts = [draft, ..entry.drafts] } }
  | Between | Spoiled => reading

def Reading.take (reading: Reading) (line: Nat) (row: Row): Reading := match row with
  | Comment => reading
  | Nothing => reading.close
  | Declares account =>
    let closed := reading.close
    { closed | declared = closed.declared.insert account }
  | Opens date description => { reading.close | current = Within { line, date, description, drafts = [] } }
  | Posts draft =>
    if reading.current == Between then
      reading.tell line draft.column "expected a date before the first account and amount"
    else if draft.account ∈ reading.declared then reading.post draft
    else
      { reading | current = Spoiled }.tell line draft.column
        "expected an account declared above, found ${draft.account.text} (write `account ${draft.account.text}`)"

def Reading.line (reading: Reading) (line: Nat) (text: Text): Reading := match Row.read text with
  | Ok row => reading.take line row
  | Err (column, message) =>
    -- An indented line belongs to the entry above it; another starts something new.
    let ended := if text.startsWith " " || text.startsWith "\t" then reading else reading.close
    { ended | current = Spoiled }.tell line column message

def Reading.lines (reading: Reading) (next: Nat): List Text → Reading
  | [] => reading.close
  | [text, ..rest] => (reading.line next text).lines (next + 1) rest

type Books = {
  declared: Set Account,
  entries: List Entry,
  problems: List Problem
}

def Books.empty: Books := { declared = Set.empty, entries = [], problems = [] }

--| Reads one more file. Accounts declared in the files before it count.
def Books.add (books: Books) (file text: Text): Books :=
  let reading := (Reading.start books.declared).lines 1 text.lines
  let problems := reading.problems.sort.map ((line, column, message) => { file, line, column, message })
  {
    declared = reading.declared,
    entries = books.entries ++ reading.entries.reverse,
    problems = books.problems ++ problems
  }

def booksOf (files: List (Text, Text)): Books := files.foldLeft Books.empty (books (file, text) => books.add file text)
