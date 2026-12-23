--| What is wrong with a text as a date. Outside `Today.Date` on purpose, as
--| `Today.SqlText` is.
namespace Today.DateText

import Std (List, Nat, Option, Text)

def daysIn (year month: Nat): Nat :=
  if month == 2 then (if year % 4 == 0 ∧ (year % 100 ≠ 0 ∨ year % 400 == 0) then 29 else 28)
  else if month == 4 ∨ month == 6 ∨ month == 9 ∨ month == 11 then 30
  else 31

--| What is wrong with a text as a date, or `None`.
def problem (text: Text): Option Text := match (text.split '-').toList.map .toNat with
  | [Some year, Some month, Some day] =>
    if month == 0 ∨ month > 12 then Some "the month is 01 to 12"
    else if day == 0 ∨ day > daysIn year month then Some "that month has ${daysIn year month} days"
    else None
  | _ => Some "a date is written 2026-12-23"
