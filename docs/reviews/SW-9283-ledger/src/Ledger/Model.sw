-- The books: money, accounts and entries.
namespace Ledger
import Std (Char, Date, Int, List, Nat, Text)

--| An amount in pence, so that sums are exact.
type Money = new Int with arithmetic

--| An account as its path, innermost name first: `assets:bank` is
--| `["bank", "assets"]`, so an account's parent is the path without its head.
type Path = List Text

def isNameChar (c: Char): Bool := !c.isWhitespace && c != ':' && c != ';'

def isPath (path: Path): Bool := !path.isEmpty && path.all (name => name != "" && name.all isNameChar)

type Account = { path: Path, named: isPath path }

--| The path as it is written, `assets:bank`.
def Path.text (path: Path): Text := path.reverse.joinWith ":"

--| The account itself, its parent, and so on up to the top.
def Path.upwards: Path → List Path
  | [] => []
  | [name, ..parent] => [[name, ..parent], ..Path.upwards parent]

def Account.of (path: Path): Option Account := if named: isPath path then Some { path, named } else None

def Account.read (text: Text): Option Account := Account.of (text.split ':').toList.reverse

def Account.text (account: Account): Text := account.path.text

--| Three capital letters.
def isCapital (c: Char): Bool := 'A'.toNat <= c.toNat && c.toNat <= 'Z'.toNat

def isCode (text: Text): Bool := text.length == 3 && text.toList.all isCapital

--| `GBP`, or nothing for an amount written without a currency.
type Currency = { code: Text, coded: code == "" || isCode code }

def Currency.none: Currency := { code = "" }

type Posting = { account: Account, amount: Money, currency: Currency }

def among (postings: List Posting) (currency: Currency): List Posting := postings.filter (.currency == currency)

def total (postings: List Posting) (currency: Currency): Money := (among postings currency).sumBy .amount

--| Whether the postings sum to zero in each of their currencies.
def isBalanced (postings: List Posting): Bool := postings.all (posting => total postings posting.currency == Money 0)

def currenciesOf (postings: List Posting): List Currency := (postings.map .currency).toSet.toList

--| Text that can stand on an entry's first line and be read back.
def isDescription (text: Text): Bool := text != "" && text.trim == text && '\n' ∉ text.toList

--| What the reader accepts. An entry that doesn't balance can't be made.
type Entry = {
  date: Date,
  description: Text,
  postings: List Posting,
  dated: Date.read date.text = Some date,
  described: isDescription description,
  several: 2 ≤ postings.length,
  balanced: isBalanced postings
}

--| The pence that `12` or `12.34` spells.
def penceOf (text: Text): Option Nat := match (text.split '.').toList with
  | [pounds] => pounds.toNat.map (* 100)
  | [pounds, pence] =>
    let whole <- pounds.toNat
    let part <- if pence.length == 2 then pence.toNat else None
    Some (whole * 100 + part)
  | _ => None

def Money.read (text: Text): Option Money := match text with
  | "-" ++ rest => (penceOf rest).map (pence => Money (-pence.toInt))
  | _ => (penceOf text).map (pence => Money pence.toInt)

def penceText (pence: Nat): Text := "${pence / 100}.${(pence % 100).toText.padLeft 2 '0'}"

--| Pounds and pence, always with both digits: `-120.00`.
def Money.text (money: Money): Text :=
  if money.value < 0 then "-" ++ penceText money.value.natAbs else penceText money.value.natAbs

type Amount = { money: Money, currency: Currency }

def Currency.read (text: Text): Option Currency :=
  if coded: isCode text then Some { code = text, coded = Inr coded } else None

--| `120.00 GBP`.
def Amount.text (amount: Amount): Text :=
  if amount.currency.code == "" then amount.money.text else "${amount.money.text} ${amount.currency.code}"

--| The dates to keep, both ends included.
type Period = { from: Option Date := None, to: Option Date := None }

def Period.holds (period: Period) (date: Date): Bool :=
  (match period.from with
    | Some first => first <= date
    | None => True)
    && (match period.to with
      | Some last => date <= last
      | None => True)

def Period.keep (period: Period) (entries: List Entry): List Entry := entries.filter (entry => period.holds entry.date)
