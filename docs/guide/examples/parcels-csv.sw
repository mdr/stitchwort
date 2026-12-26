-- Chapter 12: a query parameter given several times, and an answer in CSV.
import Std (Csv, Http, List, Nat, Spelling, Text)
import Std.Http (Hole, Path, Route)
import Std.Http.Method (Get)

type Stage = | Booked | Delivered | Lost

def Stage.spelling: Spelling Stage :=
  Spelling.of (match
    | Booked => "booked"
    | Delivered => "delivered"
    | Lost => "lost")

type Parcel = { id: Nat, stage: Stage, note: Text }

def parcels: List Parcel := [
  { id = 1, stage = Delivered, note = "left with \"Jo\", next door" },
  { id = 2, stage = Booked, note = "=HYPERLINK(\"http://a.example\")" },
  { id = 3, stage = Lost, note = "" }
]

-- begin stages
--| The stages asked for; none is all of them.
def Paths.export: Path (List Stage) := Path.from "parcels.csv" |> .queryAll (Hole.spelled "stage" Stage.spelling)

def wanted (stages: List Stage): List Parcel := if stages.isEmpty then parcels else parcels.filter (.stage ∈ stages)

test "a link repeats the parameter" :=
  Paths.export.link [Booked, Lost] == "/parcels.csv?stage=booked&stage=lost" ∧ Paths.export.link [] == "/parcels.csv"
-- end stages

-- begin csv
def Parcel.row (parcel: Parcel): List Text :=
  ["${parcel.id}", Stage.spelling.word parcel.stage, Csv.notFormula parcel.note]

def routes: Http.Routes e := [
  Route.on Get Paths.export (stages =>
    Http.okText "text/csv; charset=utf-8" (Csv.text [["id", "stage", "note"], ..(wanted stages).map .row]))
    |> .answers "text/csv; charset=utf-8"
]
-- end csv

-- begin csv-test
test "the parcels as CSV" :=
  let answer := routes.answer (Http.Test.get "/parcels.csv?stage=booked&stage=delivered")
  answer.body.toText
    == Some
        "id,stage,note\r\n1,delivered,\"left with \"\"Jo\"\", next door\"\r\n2,booked,\"'=HYPERLINK(\"\"http://a.example\"\")\"\r\n"
-- end csv-test

test "one that isn't a stage is refused, whatever the others are" :=
  (routes.answer (Http.Test.get "/parcels.csv?stage=booked&stage=eaten")).status.code == 400
