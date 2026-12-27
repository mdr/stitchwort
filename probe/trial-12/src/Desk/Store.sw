-- The desk's own tables.
namespace Desk.Store

import Desk.Schema (Schema)
import Std (Fail, Instant, List, Nat, Option, Result, Spelling, Sql, Text, byDecision)

--| How a request of the desk's stands with the company.
type Standing = | Waiting | Accepted | Refused

def Standing.spelling: Spelling Standing :=
  Spelling.of (match
    | Waiting => "waiting"
    | Accepted => "accepted"
    | Refused => "refused")

instance Standing.stored: Sql.Stored Standing := Standing.spelling.stored

--| A refund the desk was asked for. `request` is the caller's own number for it, `refund` the company's.
@[sql]
type Ask = {
  id: Nat,
  request: Text,
  payment: Text,
  pence: Nat,
  placed: Instant,
  standing: Standing,
  refund: Option Text
}

--| A refund of the company's, as the last sync found it.
@[sql]
type Row = {
  id: Text,
  payment: Text,
  pence: Nat,
  customer: Option Text,
  status: Text,
  reference: Option Text,
  created: Instant
}

type Desk = { asks: List Ask, refunds: List Row }

def Asks.table: Sql.Table Desk Ask := Sql.table .asks (key := .id) |> .withMade .id |> .withUnique .request
def Refunds.table: Sql.Table Desk Row := Sql.table .refunds (key := .id)

def Tables.all: List Sql.Described := [Asks.table.described, Refunds.table.described]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

def refundBy (id: Text): Sql.Query Desk Row := Refunds.table.all |> .whereIs .id id

def refundsWith (status: Option Text): Sql.Ordered Desk Row Row :=
  Refunds.table.all |> .whereGiven .status Sql.is status |> .ordered (Sql.descending .created) |> .thenBy (Sql.byCodePoint .id).ascending

def askFor (request: Text): Sql.Query Desk Ask := Asks.table.all |> .whereIs .request request

def waiting: Sql.Ordered Desk Ask Ask := Asks.table.all |> .whereIs .standing Waiting |> .orderBy .id

--| Puts a refund in the place of the one with its id, if there is one.
def put (row: Row): Sql.Write Desk := Refunds.table.delete .id (Sql.is row.id) |> .then (Refunds.table.insert row)

--| Writes down what the company answered, unless that is known already.
def settle (id: Nat) (standing: Standing) (refund: Option Text): Sql.Write Desk :=
  Asks.table.setThat
    [Sql.to .standing standing, Sql.to .refund refund]
    (((Sql.is id).on .id).and ((Sql.is Waiting).on .standing))
