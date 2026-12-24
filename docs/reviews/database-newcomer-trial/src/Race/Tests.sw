-- Tests of the race on the model, with no database.
namespace Race.Tests
import Race (..)
import Std (Bool, Clock, Date, Http, Instant, List, Nat, Option, Sql, Text)
import Std.Http (Request)
import Std.Http.Method (Delete, Post)
import Std.Sql.Way (Kept, Reversed)

--| When every request of a test comes.
def now: Instant := Instant.at (Date.of 2026 12 26) 11 28 20

def race: Event := {
  clubs = [{ id = 1, name = "Harriers" }, { id = 2, name = "Striders" }],
  runners = [
    { id = 1, bib = 7, name = "Ann", club = Some 1, withdrawn = False, category = "open" },
    { id = 2, bib = 9, name = "Bea", club = Some 1, withdrawn = False, category = "open" },
    { id = 3, bib = 4, name = "Cy", club = None, withdrawn = False, category = "open" },
    { id = 4, bib = 5, name = "Dee", club = Some 2, withdrawn = True, category = "open" }
  ],
  finishes = [
    { runner = 2, seconds = 1500, crossed = Instant.at (Date.of 2026 12 26) 11 25 0 },
    { runner = 1, seconds = 1620, crossed = Instant.at (Date.of 2026 12 26) 11 27 0 }
  ]
}

--| The answers to `requests` in turn, and the race afterwards.
def served (way: Sql.Way) (requests: List Request): (Event, List (Nat, Text)) := Sql.onModel race way (() =>
  Clock.fixed now (() =>
    requests.map (request =>
      let response := Http.answer respond request
      (response.status.code, response.body.toText.getOr ""))))

--| Whether the service answers the same whichever way the database does.
def sameBothWays (requests: List Request): Bool := (served Kept requests).snd == (served Reversed requests).snd

--| A finish of 1700 seconds. Each address below is written out: the
--| library checks it when the test is compiled.
def body: Text := "{\"seconds\":1700}"

def cyFinishes: Request := Http.Test.postText "/runners/3/finish" body
def cyWithdraws: Request := Http.Test.request Post "/runners/3/withdraw" "".utf8

test "what the results query sends" :=
  results.statement.text
    == "select \"r\".\"bib\", \"r\".\"name\", \"l\".\"seconds\", \"l\".\"crossed\" from (select \"runner\", \"seconds\", \"crossed\" from \"finishes\") as \"l\" join (select \"id\", \"bib\", \"name\", \"club\", \"withdrawn\", \"category\" from \"runners\") as \"r\" on \"l\".\"runner\" = \"r\".\"id\" order by \"l\".\"seconds\", \"r\".\"bib\""

test "the results, fastest first" :=
  (results.run race).map .name == ["Bea", "Ann"] ∧ sameBothWays [Http.Test.get "/results"]

test "a finish is recorded with the time the request came, and the results show it" :=
  let (_, answers) := served Kept [cyFinishes, Http.Test.get "/results"]
  (answers.map .snd).any (.contains "{\"bib\":4,\"name\":\"Cy\",\"seconds\":1700,\"crossed\":\"2026-12-26T11:28:20Z\"}")

test "a club's runners, and everyone's, without the withdrawn" :=
  ((entered (Some 1)).run race).map .bib == [7, 9]
    ∧ ((entered None).run race).map .bib == [4, 7, 9]
    ∧ sameBothWays [Http.Test.get "/runners?club=1", Http.Test.get "/runners"]

test "an entry is refused for a bib that is taken, and for a club that isn't there" :=
  let entry := (body: Text) => Http.Test.postText "/runners" body
  (served Kept [
        entry "{\"bib\":7,\"name\":\"Eve\"}",
        entry "{\"bib\":70,\"name\":\"Eve\",\"club\":9}",
        entry "{\"bib\":70,\"name\":\"Eve\",\"club\":2}"
      ]).snd.map .fst
    == [409, 422, 201]

test "a finish is recorded once, and not for the withdrawn or for nobody" :=
  let asked :=
    [cyFinishes, cyFinishes, Http.Test.postText "/runners/4/finish" body, Http.Test.postText "/runners/99/finish" body]
  let (after, answers) := served Kept asked
  answers.map .fst == [204, 409, 409, 404] ∧ after.finishes.map .runner == [3, 2, 1] ∧ sameBothWays asked

test "a runner withdraws, unless they have finished" :=
  let asked := [cyWithdraws, Http.Test.request Post "/runners/1/withdraw" "".utf8, cyFinishes]
  (served Kept asked).snd.map .fst == [204, 409, 409] ∧ sameBothWays asked

test "a runner in the results can't be removed" :=
  let asked := [Http.Test.request Delete "/runners/1" "".utf8, Http.Test.request Delete "/runners/3" "".utf8]
  let (after, answers) := served Kept asked
  answers.map .fst == [409, 204] ∧ after.runners.map .id == [1, 2, 4] ∧ sameBothWays asked

test "runners by club, whichever way" :=
  (served Kept [Http.Test.get "/clubs/runners"]).snd.map .snd
    == ["[{\"club\":1,\"runners\":2},{\"club\":2,\"runners\":1},{\"runners\":1}]"]
    ∧ sameBothWays [Http.Test.get "/clubs/runners"]
