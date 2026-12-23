--| A date written in the source today, for checked-text.md: `Date.of
--| "2026-12-23"`, refused by the compiler when it isn't a date.
namespace Today.Date

import Std (List, Nat, Option, Text)
import Today.DateText (problem)

abstract type Date = { year: Nat, month: Nat, day: Nat }

def Date.parts: List (Option Nat) → Option Date
  | [Some year, Some month, Some day] => Some { year, month, day }
  | _ => None

--| A date read at run time: `None` for a text that isn't one.
def Date.read (text: Text): Option Date :=
  if (problem text).isSome then None else Date.parts ((text.split '-').toList.map .toNat)

--| A date from a text the compiler can read.
def Date.of (text: Text) [auto fine: problem text = None]: Date :=
  (Date.read text).getOr { year = 1970, month = 1, day = 1 }

def Date.show (date: Date): Text := "${date.day}.${date.month}.${date.year}"
