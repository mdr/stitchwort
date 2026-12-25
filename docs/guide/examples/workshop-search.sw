-- Chapter 14: the customers' address book of the workshop, for searching a
-- text, fetching the children of some rows, and a test written by hand.
import Std (Fail, List, Nat, Sql, Text)
import Std.Sql.Piece (Raw, Hole)
import Std.Sql.Value (Whole)
import Std.Sql.Way (Kept)

@[sql]
type Customer = { id: Nat, name: Text }

@[sql]
type Phone = { id: Nat, customer: Nat, number: Text }

type Book = { customers: List Customer, phones: List Phone }

def Customers.table: Sql.Table Book Customer := Sql.table .customers (key := .id)

def Phones.table: Sql.Table Book Phone := Sql.table .phones (key := .id)

-- begin search
--| The customers whose name has `part` in it, in capitals or not.
def named (part: Text): Sql.Ordered Book Customer Customer :=
  Customers.table.all |> .where .name (Sql.containsIgnoringCase part) |> .orderBy .id
-- end search

-- begin children
--| Each customer with their phones: one query for all the phones.
def withPhones (customers: List Customer): {Sql Book, Fail} List (Customer, List Phone) :=
  let phones := (Phones.table.all |> .where .customer (Sql.isIn (customers.map .id)) |> .orderBy .id).fetch
  customers.map (customer => (customer, phones.filter (.customer == customer.id)))
-- end children

-- begin by-hand
--| The text has more than `count` characters.
def longerThan (count: Nat): Sql.Test Text := {
  pieces = subject => [Raw "char_length(${subject}) > ", Hole (Whole count.toInt), Raw "::bigint"],
  truth = text => Some (text.length > count)
}
-- end by-hand

def book: Book := {
  customers = [{ id = 1, name = "José Ñandú" }, { id = 2, name = "Ada" }, { id = 3, name = "Sjoerd" }],
  phones = [
    { id = 1, customer = 1, number = "555" },
    { id = 2, customer = 3, number = "777" },
    { id = 3, customer = 1, number = "556" }
  ]
}

-- begin search-test
test "found however it is typed, each with their phones" :=
  (named "JOSÉ").run book |> .map .id == [1]
    ∧ ((Sql.onModel book Kept (() => Fail.toResult (() => withPhones (named "jo").fetch))).snd.map
      (.map ((customer, phones) => (customer.id, phones.map .number))))
      == Ok [(1, ["555", "556"]), (3, ["777"])]
-- end search-test

test "a test written by hand" := (Customers.table.all |> .where .name (longerThan 5)).run book |> .map .id == [1, 3]
