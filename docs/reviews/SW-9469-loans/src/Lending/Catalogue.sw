--| The outside catalogue: `GET /isbn/{isbn}` answers a book's title and authors.
namespace Lending.Catalogue
import Std (Duration, List, Option, Result, Text)
import Std.Http (Client, Hole, Origin, Path, Problem, Status)
import Std.Http.Method (Get)
import Std.Http.Problem (Refused)

--| `authors` is missing, null or empty where the catalogue knows nobody.
@[json]
type Entry = { title: Text, authors: Option (List Text) }

type Answer =
  | Found (title authors: Text)
  | Unknown
  | Down (why: Text)
  | Rubbish (why: Text)

def Paths.entry: Path Text := Path.from "isbn" |> .hole (Hole.text "isbn")

--| Asks once, for two seconds at most, since the service answers nobody else meanwhile.
def looked (catalogue: Origin) (isbn: Text): {Client} Answer :=
  match Client.call Get catalogue Paths.entry isbn Entry (within := Duration.ofSeconds 2) with
    | Ok entry =>
      if entry.title.trim == "" then Rubbish "a book with no title"
      else Found entry.title.trim ((entry.authors.getOr []).joinWith ", ")
    | Err (Refused response _) if response.status == Status.notFound => Unknown
    | Err problem => if problem.isOutage then Down problem.describe else Rubbish problem.describe

--| The digits of an ISBN-13, written with hyphens or without, if its check digit is right.
def isbnOf (written: Text): Option Text :=
  let digits := written.replace "-" ""
  let values := digits.toList.filterMap .digitValue
  let sum := (values.withIndex.map ((i, d) => if i % 2 == 0 then d else 3 * d)).sum
  if digits.length == 13 ∧ values.length == 13 ∧ sum % 10 == 0 then Some digits else None
