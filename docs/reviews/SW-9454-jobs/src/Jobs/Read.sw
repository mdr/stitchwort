-- The file: one job a line, `name: takes 5, fails 2, tries 3, priority 1, at 0`. All but `takes` may be left out.
namespace Jobs
import Std (Fail, List, Map, Nat, Text)

def keys: List Text := ["takes", "fails", "tries", "priority", "at", "cancelled"]

def readField (field: Text): {Fail} (Text, Nat) :=
  let [key, number] := field.words else Fail.fail "expected a word and a number, got '${field.trim}'"
  if key ∉ keys then Fail.fail "unknown word '${key}', expected one of ${keys.joinWith ", "}"
  (key, number.toNat.orFail "expected a whole number after '${key}', got '${number}'")

def readFields (fields: List Text): {Fail} Map Text Nat := fields.foldLeft Map.empty (known field =>
  let (key, number) := readField field
  if key ∈ known then Fail.fail "'${key}' is given twice"
  known.insert key number)

def readJob (line: Text): {Fail} Job :=
  let [name, fields] := line.split ':' else Fail.fail "expected 'name: takes N, …', got '${line.trim}'"
  if name.trim == "" then Fail.fail "the job has no name"
  let known := readFields (fields.split ',').toList
  let allowed := known.getOr "tries" 1
  if allowed == 0 then Fail.fail "a job needs at least one try"
  {
    name = name.trim,
    duration = known.get "takes" |> .orFail "'takes' is missing",
    failures = known.getOr "fails" 0,
    allowed,
    priority = known.getOr "priority" 0,
    arrival = known.getOr "at" 0,
    cancelled = known.get "cancelled"
  }

-- Blank lines and lines that start with `#` are skipped.
def readJobs (text: Text): {Fail} List Job :=
  text.lines.withIndex
    |> .filter ((_, line) => line.trim != "" && !line.trim.startsWith "#")
    |> .map ((index, line) => Fail.context "line ${index + 1}" (() => readJob line))
