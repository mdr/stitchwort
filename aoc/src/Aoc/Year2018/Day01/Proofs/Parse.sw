--| What `parseChanges` reads. Soundness: when it succeeds, each line of the
--| input writes the change in the same place, as `Parse.int` reads a number
--| (digits, with an optional `+` or `-` in front: a bare `5` is allowed too).
--| Completeness: every such input parses.

namespace Aoc.Year2018.Day01.Proofs
import Aoc.Year2018.Day01 (..)
import Std (Fail, Int, List, NonEmptyList, Parse, Result, Text)

--| If `input` parses as `changes`, the lines of `input` and the changes pair
--| up one to one, each line writing its change.
theorem parseChangesSound ∀ (input: Text) (changes: NonEmptyList Int)
    (parsed: tryParseChanges input = Ok changes):
    List.All2 Parse.IntRead (input.lines.map Text.toList) changes.toList :=
  let readLines := eachLineGaveChanges input changes parsed
  Parse.eachLineReads input Parse.int Parse.IntRead changes.toList readLines Parse.readsInt

--| If `input` parses as `changes`, reading each line on its own (the first
--| step of `parseChanges`, before the check that there is at least one) gave
--| the same changes, as a plain list.
theorem eachLineGaveChanges ∀ (input: Text) (changes: NonEmptyList Int)
    (parsed: tryParseChanges input = Ok changes):
    Fail.toResult (() => Parse.eachLine input Parse.int) = Ok changes.toList :=
  let split := rewrite repeatedly [Fail.toResultThen] at parsed
  match Fail.toResult (() => Parse.eachLine input Parse.int) with
    | Ok values =>
      match values with
        | [first, ..rest] => rewrite (Result.okInjective split).flipped

--| If the lines of `input` and `changes` pair up one to one, each line
--| writing its change, then `input` parses as `changes`: the converse of
--| `parseChangesSound`.
theorem parseChangesComplete ∀ (input: Text) (changes: NonEmptyList Int)
    (written: List.All2 Parse.IntRead (input.lines.map Text.toList) changes.toList):
    tryParseChanges input = Ok changes :=
  let readsEach :=
    List.all2Weaken (line change writesIt => Parse.runsIntRead line change writesIt [] byComputing) _ _ written
  let readLines := Parse.runsEachLine input Parse.int changes.toList readsEach
  rewrite repeatedly [Fail.toResultThen, readLines]
