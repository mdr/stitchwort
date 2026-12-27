-- expect-error: E-INSTANCE-NONE
-- A `Spelling` is for a closed set of words: one for a type that holds any
-- other word is refused with the open one, and so is a condition on the type
-- without a column's instance.
import Std (Json, Spelling, Sql, Text)

@[json, json.names "snake_case"]
type Status = | Pending | Succeeded | @[json.other] Other (word: Text)

def Status.words: Spelling Status :=
  Spelling.of (match
    | Pending => "pending"
    | Succeeded => "succeeded"
    | Other word => word)

def isPending: Sql.Test Status := Sql.is Pending

-- One that isn't of words.
type Size = { grams: Text }

def Size.words: Spelling Size := Spelling.of (.grams)
