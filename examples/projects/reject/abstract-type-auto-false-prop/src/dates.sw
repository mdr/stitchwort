-- The home: a date is made from a text the compiler can check.
namespace Dates
import Std (List, Nat, Option, Text)

abstract type Date = { year: Nat, month: Nat, day: Nat }

--| What is wrong with a text as a date, or `None`.
def problem (text: Text): Option Text := match (text.split '-').toList.map .toNat with
  | [Some year, Some month, Some day] =>
    if month == 0 ∨ month > 12 then Some "the month is 01 to 12"
    else if day == 0 ∨ day > 31 then Some "the day is 01 to 31"
    else None
  | _ => Some "a date is written 2026-12-23"

--| The text is a date.
def fine (text: Text): Prop := problem text = None

def Date.parts: List (Option Nat) → Option Date
  | [Some year, Some month, Some day] => Some { year, month, day }
  | _ => None

--| A date from a text the compiler can read.
def Date.of (text: Text) [auto ok: problem text = None]: Date :=
  (Date.parts ((text.split '-').toList.map .toNat)).getOr { year = 1970, month = 1, day = 1 }

--| The same, asking for the home's own proposition.
def Date.checked (text: Text) [auto ok: fine text]: Date :=
  (Date.parts ((text.split '-').toList.map .toNat)).getOr { year = 1970, month = 1, day = 1 }

def Date.show (date: Date): Text := "${date.day}.${date.month}.${date.year}"
