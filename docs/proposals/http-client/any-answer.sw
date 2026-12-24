-- docs/proposals/http-client.md, §14 (SW-7771): a rule about the data,
-- proved of a handler whatever the address service answers.
-- Run: stitchwort check docs/proposals/http-client/any-answer.sw
import Std (Fail, Http, Json, List, Nat, Option, Result, SafeNat, Sql, Text, Throw, Void)
import Std.Http (ApiError, Response, Status)

ability Zones where
  find: Text → {Zones} Option Nat

--| Any address service at all: `answers` is what it says for each postcode.
def Zones.answering (answers: Text → Option Nat) (prog: () → {Zones | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Zones.find postcode, resume => resume (answers postcode)

@[sql]
type Quote = { id: Nat, postcode: Text, pence: Nat }

type Book = { quotes: List Quote }

def Quotes.table: Sql.Table Book Quote := Sql.table .quotes (key := .id) |> .withMade .id

@[json]
type Ask = { postcode: Text, grams: SafeNat }

def save (postcode: Text) (zone: Nat): Sql.Add Book :=
  Quotes.table.add (id => { id, postcode, pence = Succ (zone * 100) })

def quoted (ask: Ask): {Zones, Sql Book, Fail, Throw ApiError} Response := match Zones.find ask.postcode with
  | None => Http.refuse Status.unprocessable "unknown_postcode" "we don't deliver there"
  | Some zone =>
    match (save ask.postcode zone).save with
      | Ok id => Http.created [codec := Json.digits] id
      | Err _ => Http.refuse Status.conflict "not_saved" "the quote could not be saved"

--| No quote is free.
def Book.Priced (book: Book): Prop := ∀ (quote: Quote) (member: quote ∈ book.quotes) => 0 < quote.pence

theorem savePriced ∀ (book after: Book) (postcode: Text) (zone id: Nat)
    (before: book.Priced) (done: (save postcode zone).Allows book (Ok (id, after))):
    after.Priced :=
  (rewrite (save postcode zone).savedIs book id after done then
    (quote member =>
      match member with
        | Inl isNew => rewrite <- isNew
        | Inr old => before quote old))

--| Whatever the address service answers, a request for a quote leaves no free quote.
theorem quotedPriced ∀ (answers: Text → Option Nat) (book: Book) (way: Sql.Way) (ask: Ask) (before: book.Priced):
    Sql.keeps Book.Priced book way (Sql.outcome (() => Zones.answering answers (() => quoted ask))) :=
  match said: answers ask.postcode with
    | None => before
    | Some zone =>
      match ran: (save ask.postcode zone).onModel way book with
        | Ok (id, after) =>
          savePriced book after ask.postcode zone id before (Sql.Add.onModelSaved _ way book after id ran)
        | Err clash => before
