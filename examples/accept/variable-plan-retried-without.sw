-- A call planned by checking a variable first (`Parse.runsPure _ after`,
-- whose conclusion mentions `after`, SW-5220) inside a lemma that has no
-- such plan (`Parse.runsBind num _ …`: its conclusion mentions `num`, a
-- definition). Planned that way, `runsPure`'s conclusion met its goal first
-- and left `runsBind`'s `j` and value unknown, and the comparison of
-- `runsBind`'s conclusion with the goal then failed: the shape of AoC 2020
-- day 16's `runsRule`. A body that fails after that rule made a plan is
-- checked again without it, so the rule never rejects what the ordinary
-- order accepts.

import Std (List, Nat, Parse)

type Span = { low: Nat, high: Nat }

def num(): {Parse Char} Nat := Parse.nat()

def span(): {Parse Char} Span :=
  let low := num()
  Parse.char '-'
  let high := num()
  { low, high }

theorem runsSpan ∀ (lowRead highRead after: List Char) (low high: Nat)
    (lowRuns: Parse.Runs num lowRead ((['-'] ++ highRead) ++ after) low)
    (highRuns: Parse.Runs num highRead ([] ++ after) high):
    Parse.Runs span (lowRead ++ (['-'] ++ highRead)) after { low, high } :=
  Parse.runsBind num _ lowRead
    (['-'] ++ highRead) _
    after
    low _
    byComputing
    lowRuns
    (Parse.runsBind
      (() => Parse.char '-') _
      ['-']
      highRead _
      after
      () _
      byComputing
      (Parse.runsChar '-' _)
      (Parse.runsBind num _ highRead [] _ after high _
        (List.appendNil highRead).flipped
        highRuns
        (Parse.runsPure _ after)))
