-- What the reports say: balances with their parents, and an account's register.
namespace Ledger
import Std (Date, List, Map, Nat, Text)

--| Every posting in one currency; each report is made for one currency at a time.
def postingsOf (entries: List Entry) (currency: Currency): List Posting :=
  entries.flatMap (entry => among entry.postings currency)

def currenciesIn (entries: List Entry): List Currency := currenciesOf (entries.flatMap .postings)

--| Adds a posting to its account and to every parent.
def addPosting (balances: Map Path Money) (posting: Posting): Map Path Money :=
  posting.account.path.upwards.foldLeft balances (sums path => sums.insertWith path posting.amount (+))

--| The balance of every account used and of its parents, each with all that is under it.
def balancesOf (entries: List Entry) (currency: Currency): Map Path Money :=
  (postingsOf entries currency).foldLeft Map.empty addPosting

--| The balance of the books: the accounts that have no parent.
def bottomLine (balances: Map Path Money): Money := balances.toList.filter (.fst.length == 1) |> .sumBy .snd

type Line = {
  date: Date,
  description: Text,
  account: Path,
  amount: Money,
  running: Money
}

def Entry.linesFor (entry: Entry) (path: Path) (currency: Currency): List (Entry, Posting) :=
  among entry.postings currency
    |> .filter (posting => path ∈ posting.account.path.upwards)
    |> .map (posting => (entry, posting))

def runningFrom (sofar: Money): List (Entry, Posting) → List Line
  | [] => []
  | [(entry, posting), ..rest] =>
    let running := sofar + posting.amount
    [
      {
        date = entry.date,
        description = entry.description,
        account = posting.account.path,
        amount = posting.amount,
        running
      },
      ..runningFrom running rest
    ]

--| The postings in one currency to an account and to those under it, with the balance after each.
def register (entries: List Entry) (path: Path) (currency: Currency): List Line :=
  runningFrom (Money 0) (entries.flatMap (.linesFor path currency))

--| Rows of cells as lines with their columns lined up, the last ones to the right.
def columns (left: Nat) (rows: List (List Text)): List Text :=
  let widths := rows.map (.map .length) |> .foldLeft [] widest
  rows.map (row => (cells 0 left widths row).joinWith "  " |> .trimEnd)

def widest: List Nat → List Nat → List Nat
  | [a, ..as], [b, ..bs] => [Nat.max a b, ..widest as bs]
  | [], bs => bs
  | as, [] => as

def cells (at left: Nat): List Nat → List Text → List Text
  | [width, ..widths], [cell, ..rest] =>
    [if at < left then cell.padRight width ' ' else cell.padLeft width ' ', ..cells (at + 1) left widths rest]
  | _, rest => rest

def balanceReport (entries: List Entry): List Text :=
  let table := (currency: Currency) =>
    let balances := balancesOf entries currency
    let rows := balances.toList.sortOn .fst.reverse
    [
      ..rows.map ((path, amount) => [path.text, amount.text, currency.code]),
      ["total", (bottomLine balances).text, currency.code]
    ]
  columns 1 (currenciesIn entries |> .flatMap table)

def registerReport (entries: List Entry) (path: Path): List Text :=
  let table := (currency: Currency) =>
    (register entries path currency).map (line =>
      [line.date.text, line.description, line.account.text, line.amount.text, line.running.text, currency.code])
  columns 3 (currenciesIn entries |> .flatMap table)
