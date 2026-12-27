-- expect-error: E-TYPE-MISMATCH
-- `Hole.spelled` takes the words of a closed set. For words that may grow the
-- error names `Hole.openSpelled`.
import Std (Http, Json, Option, Spelling, Text)
import Std.Http (Hole, Path)

@[json, json.names "snake_case"]
type Status = | Pending | Succeeded | @[json.other] Other (word: Text)

def Status.spelling: Spelling.Open Status := Json.openSpelling Other cases

def refunds: Path (Option Status) := Path.from "refunds" |> .query (Hole.spelled "status" Status.spelling)
