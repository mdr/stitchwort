-- The race's records, the model of its database, and its tables.
namespace Race
import Std (Instant, List, Nat, Option, Sql, Text)

--| A running club. The database numbers the clubs.
@[sql]
type Club = { id: Nat, name: Text }

--| Someone entered for the race, in a category such as `open`. `club` is `None` for a runner of no club.
@[sql]
type Runner = {
  id: Nat,
  bib: Nat,
  name: Text,
  club: Option Nat,
  withdrawn: Bool,
  category: Text
}

--| A runner's arrival: the time taken, in seconds, and when they crossed the line.
@[sql]
type Finish = { runner: Nat, seconds: Nat, crossed: Instant }

--| Everything the race's database holds: the model of it.
type Event = { clubs: List Club, runners: List Runner, finishes: List Finish }

--| A runner may be of a club: `runners.club` refers to `clubs.id`.
def Event.clubOf: Sql.Link Event Runner Club := Sql.link .runners .club (to := .clubs) (key := .id)

--| A finish is a runner's: `finishes.runner` refers to `runners.id`.
def Event.finishOf: Sql.Link Event Finish Runner := Sql.link .finishes .runner (to := .runners) (key := .id)

def Clubs.table: Sql.Table Event Club :=
  Sql.table .clubs (key := .id) |> .withMade .id |> .withUnique .name |> .referredToBy Event.clubOf

def Runners.table: Sql.Table Event Runner :=
  Sql.table .runners (key := .id)
    |> .withMade .id
    |> .withUnique .bib
    |> .refersBy Event.clubOf
    |> .referredToBy Event.finishOf

def Finishes.table: Sql.Table Event Finish := Sql.table .finishes (key := .runner) |> .refersBy Event.finishOf
