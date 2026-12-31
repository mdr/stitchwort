namespace Ledger.Tests
import Ledger (..)
import Std (Date, List, Option, Text)

def books (text: Text): Books := booksOf [("a", text)]

--| The places and messages of a file's mistakes.
def mistakes (text: Text): List Text := (books text).problems.map .text

def accounts: Text := """
  account assets:bank
  account assets:cash
  account expenses:hall
  account income:subs
  """

def example: Text := accounts ++ """

  ; What the club did
  2026-12-01 Subscriptions
    assets:bank     300.00
    income:subs

  2026-12-31 Hall hire
    expenses:hall   120.00
    ; paid late
    assets:bank    -120.00
  2027-01-02 Cash from the bank
    assets:cash  50
    assets:bank
  """

test "amounts are read" :=
  ["120.00", "-0.05", "12", "0.5", "1.234", "", "-", ".50", "1.", "--1"].map Money.read
    == [Some (Money 12000), Some (Money (-5)), Some (Money 1200), None, None, None, None, None, None, None]
test "amounts are written" :=
  [Money 12000, Money (-5), Money 7, Money 0].map .text == ["120.00", "-0.05", "0.07", "0.00"]

test "accounts" :=
  ["assets:bank", "assets", "a::b", ":a", "", "a:"].map (name => (Account.read name).map .path)
    == [Some ["bank", "assets"], Some ["assets"], None, None, None, None]

test "the example has no mistakes" := mistakes example == []
test "the example's entries" :=
  (books example).entries.map (e => (e.date.text, e.description, e.postings.map .text))
    == [
      ("2026-12-01", "Subscriptions", ["  assets:bank  300.00", "  income:subs  -300.00"]),
      ("2026-12-31", "Hall hire", ["  expenses:hall  120.00", "  assets:bank  -120.00"]),
      ("2027-01-02", "Cash from the bank", ["  assets:cash  50.00", "  assets:bank  -50.00"])
    ]

test "a date that doesn't exist" :=
  mistakes "${accounts}2026-02-30 Nothing\n  assets:bank 1.00\n"
    == ["a:5:1: expected a date such as 2026-12-31 or `account`, got '2026-02-30'"]
def abroad: Text := accounts ++ """
  2026-05-01 Conference
    expenses:hall   100.00 GBP
    expenses:hall    15.50 EUR
    assets:bank    -100.00 GBP
    assets:cash
  2026-05-02 Money changed
    assets:cash      12.00 EUR
    assets:bank     -10.00 GBP
    income:subs
  """

test "an entry balances in each currency" := mistakes abroad == []
test "a balance for each currency" :=
  balanceReport (books abroad).entries
    == ["assets           -3.50  EUR", "assets:cash      -3.50  EUR", "expenses         15.50  EUR",
      "expenses:hall    15.50  EUR", "income          -12.00  EUR", "income:subs     -12.00  EUR",
      "total             0.00  EUR", "assets         -110.00  GBP", "assets:bank    -110.00  GBP",
      "assets:cash       0.00  GBP", "expenses        100.00  GBP", "expenses:hall   100.00  GBP",
      "income           10.00  GBP", "income:subs      10.00  GBP", "total             0.00  GBP"]
test "currencies aren't mixed" :=
  mistakes "${accounts}2026-03-01 Bad\n  assets:bank  1.00 GBP\n  assets:cash -1.00 EUR\n"
    == ["a:5:1: expected an entry that balances, found one that sums to -1.00 EUR and 1.00 GBP"]
test "a bad currency" :=
  mistakes "${accounts}2026-03-01 Bad\n  assets:bank  1.00 pounds\n  assets:cash\n"
    == ["a:6:21: expected a currency such as GBP, got 'pounds'"]
test "a bad amount" :=
  mistakes "${accounts}2026-03-01 Bad\n  assets:bank  12.5\n  assets:cash\n"
    == ["a:6:16: expected an amount such as 120.00, got '12.5'"]
test "an entry that doesn't balance" :=
  mistakes "${accounts}2026-03-01 Bad\n  assets:bank  12.50\n  assets:cash -12.05\n"
    == ["a:5:1: expected an entry that balances, found one that sums to 0.45"]
test "two amounts left out" :=
  mistakes "${accounts}2026-03-01 Bad\n  assets:bank\n  assets:cash\n"
    == ["a:5:1: expected at most one amount left out, found 2"]
test "an account that isn't declared" :=
  mistakes "account a\n2026-03-01 Bad\n  a 1.00\n  b\n"
    == ["a:4:3: expected an account declared above, found b (write `account b`)"]
test "an account declared too late" := (mistakes "2026-03-01 Bad\n  a 1.00\n  a\naccount a\n").length == 2
test "one line isn't enough" :=
  mistakes "account a\n2026-03-01 Bad\n  a 0.00\n"
    == ["a:2:1: expected two or more lines of account and amount, found 1"]
test "every mistake is told, in the file's order" :=
  (books
      "account a\n2026-03-01 X\n  a 1\n  a 2\n2026-03-32 Y\n  a 1\n\n  a 1\naccount\n2026-03-01 Z\n  a 1x\n  b 1y\n").problems.map
    (p => (p.line, p.column))
    == [(2, 1), (5, 1), (8, 3), (9, 8), (11, 5), (12, 5)]
test "accounts of an earlier file count" :=
  let both := booksOf [("a", accounts), ("b", "2026-03-01 X\n  assets:bank 1\n  assets:cash\n")]
  (both.problems, both.entries.length) == ([], 1)

test "the balance" :=
  balanceReport (books example).entries
    == ["assets          180.00", "assets:bank     130.00", "assets:cash      50.00", "expenses        120.00",
      "expenses:hall   120.00", "income         -300.00", "income:subs    -300.00", "total             0.00"]
test "the register of a parent" :=
  registerReport (books example).entries ["assets"]
    == ["2026-12-01  Subscriptions       assets:bank   300.00  300.00",
      "2026-12-31  Hall hire           assets:bank  -120.00  180.00",
      "2027-01-02  Cash from the bank  assets:cash    50.00  230.00",
      "2027-01-02  Cash from the bank  assets:bank   -50.00  180.00"]

def kept (period: Period): List Text := (period.keep (books example).entries).map .description

test "both ends of a period are kept" :=
  kept { from = Some (Date.of 2026 12 1), to = Some (Date.of 2026 12 31) } == ["Subscriptions", "Hall hire"]
    ∧ kept { from = Some (Date.of 2026 12 2) } == ["Hall hire", "Cash from the bank"]
    ∧ kept { to = Some (Date.of 2026 12 30) } == ["Subscriptions"]
    ∧ (kept {}).length == 3

test "what is printed reads as the same books" :=
  let first := books (example ++ "\n" ++ abroad)
  let again := books ((printed first.declared.toList first.entries).joinWith "\n")
  (again.problems, again.declared, again.entries) == ([], first.declared, first.entries)
