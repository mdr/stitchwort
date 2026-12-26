namespace Billing.Customers

import Billing.Model (Agency, Customer, Customers)
import Std (Bool, Char, Fail, Http, Int, Json, List, Nat, Option, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Response, Status)
import Std.Sql.Clash (CheckFails, Taken)

@[json]
type NewCustomer = {
  legalName: Text,
  tradingName: Option Text,
  email: Text,
  country: Text,
  termDays: SafeNat
}

@[json]
type CustomerView = {
  @[json.digits] id: Nat,
  legalName: Text,
  tradingName: Option Text,
  email: Text,
  country: Text,
  @[json.digits] termDays: Nat
}

def Customer.view (customer: Customer): CustomerView := {
  id = customer.id,
  legalName = customer.legalName,
  tradingName = customer.tradingName,
  email = customer.email,
  country = customer.country,
  termDays = customer.termDays
}

def isCountry (text: Text): Bool := text.length == 2 ∧ text.toList.all (char => 'A' ≤ char ∧ char ≤ 'Z')

--| Refuses a customer with a field that can't be right.
def NewCustomer.check (new: NewCustomer): {Throw ApiError} () :=
  let refuse: Text → {Throw ApiError} () := message => Http.refuse Status.unprocessable "bad_customer" message
  if new.legalName.trim == "" then refuse "legalName: a customer has a legal name"
  if new.tradingName.any (.trim == "") then refuse "tradingName: leave it out if there is none"
  if !(new.email.contains "@") then refuse "email: expected an e-mail address"
  if !(isCountry new.country) then refuse "country: expected a code of two capitals, such as GB"
  ()

def newCustomer (new: NewCustomer): Sql.Add Agency := Customers.table.add (id =>
  {
    id,
    email = new.email,
    country = new.country,
    termDays = new.termDays.toNat,
    legalName = new.legalName,
    tradingName = new.tradingName
  })

def added (new: NewCustomer) (): {Sql Agency, Fail, Throw ApiError} Response :=
  new.check
  match (newCustomer new).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err (Taken _) => Http.refuse Status.conflict "email_taken" "there is a customer with that e-mail address"
    | Err (CheckFails _ _) => Http.refuse Status.unprocessable "bad_customer" "termDays: at most 365"
    | Err _ => Http.refuse Status.conflict "not_added" "the customer could not be added"

def listed (): {Sql Agency, Fail, Throw ApiError} Response :=
  Http.ok ((Customers.table.all.orderBy .id).fetch.map .view)
