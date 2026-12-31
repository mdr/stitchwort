-- The register and the balance agree.
namespace Ledger.Proofs
import Ledger (..)
import Std (Eq, List, Map, Nat, Text, NonEmptyList)

theorem upwardsNoLonger ∀ (path from: Path) (above: path ∈ from.upwards): path.length ≤ from.length := match from with
  | [name, ..parent] =>
    match above with
      | Inl same => arithmetic [Eq.cong .length same]
      | Inr further => arithmetic [upwardsNoLonger path parent further]

--| An account counts once among the accounts above another, however its names repeat.
theorem occursOnce ∀ (path: Path) (amount: Money) (from: Path):
    occurs (== path) amount from.upwards = (if path ∈ from.upwards then amount else Money 0) :=
  match from with
    | [] => byComputing
    | [name, ..parent] =>
      let ih := occursOnce path amount parent
      let itself := [name, ..parent] == path
      match same: itself with
        | True =>
          match above: (path ∈ parent.upwards: Bool) with
            | True => arithmetic [upwardsNoLonger path parent above.read, Eq.cong .length same.read]
            | False => arithmetic [ih]
        | False => arithmetic [ih]

--| The running balance of the last line, or `before` where there is none.
def runningAfter (before: Money) (lines: List Line): Money := (lines.last.map .running).getOrElse before

theorem runningAfterCons ∀ (before: Money) (line: Line) (lines: List Line):
    runningAfter before [line, ..lines] = runningAfter line.running lines :=
  match lines with
    | [] => byComputing
    | [next, ..rest] => rewrite NonEmptyList.lastFromToList

theorem runningIsSum ∀ (sofar: Money) (rows: List (Entry, Posting)):
    runningAfter sofar (runningFrom sofar rows) = sofar + rows.sumBy (row => row.snd.amount) :=
  match rows with
    | [] => arithmetic
    | [(entry, posting), ..rest] =>
      rewrite runningAfterCons, List.sumByCons then arithmetic [runningIsSum (sofar + posting.amount) rest]

theorem entryCounted ∀ (path: Path) (entry: Entry) (postings: List Posting):
    (postings.filter (posting => path ∈ posting.account.path.upwards) |> .map (posting => (entry, posting))).sumBy
      (row => row.snd.amount)
      = counted (== path) postings :=
  match postings with
    | [] => byComputing
    | [posting, ..rest] =>
      let above := (posting: Posting) => (path ∈ posting.account.path.upwards: Bool)
      let ih := entryCounted path entry rest
      rewrite List.sumByMap, List.sumByFilter at ih then
        rewrite List.sumByMap, List.sumByFilter [posting, ..rest] .amount above, List.sumByCons then
          arithmetic [ih, occursOnce path posting.amount posting.account.path]

theorem countedAppend ∀ (keep: Path → Bool) (before after: List Posting):
    counted keep (before ++ after) = counted keep before + counted keep after :=
  match before with
    | [] => arithmetic
    | [posting, ..rest] => arithmetic [countedAppend keep rest after]

theorem entriesCounted ∀ (path: Path) (currency: Currency) (entries: List Entry):
    (entries.flatMap (.linesFor path currency)).sumBy (row => row.snd.amount)
      = counted (== path) (postingsOf entries currency) :=
  match entries with
    | [] => byComputing
    | [entry, ..rest] =>
      arithmetic [
        List.sumByAppend (entry.linesFor path currency) (rest.flatMap (.linesFor path currency)) (row =>
          row.snd.amount),
        entryCounted path entry (among entry.postings currency),
        countedAppend (== path) (among entry.postings currency) (postingsOf rest currency),
        entriesCounted path currency rest
      ]

--| The register's last running balance is what `balance` says of the account,
--| over the same entries. `ledger` keeps a period's entries before either report.
theorem registerEndsAtBalance ∀ (entries: List Entry) (path: Path) (currency: Currency):
    runningAfter (Money 0) (register entries path currency) = balanceAt (balancesOf entries currency) path :=
  arithmetic [
    runningIsSum (Money 0) (entries.flatMap (.linesFor path currency)),
    entriesCounted path currency entries,
    measurePostings (== path) (b => balanceAt b path) (balanceMeasures path) (postingsOf entries currency) Map.empty
  ]
