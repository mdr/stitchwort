-- expect-error: E-TYPE-MISMATCH
-- A numeral is never a type with only `Add`: generic code over `Add` writes
-- `Add.zero` (docs/proposals/interfaces.md §5.13; a ring's numerals, D4002).
def total [auto add: Add a] (xs: List a): a := xs.foldLeft 0 (acc x => acc + x)
