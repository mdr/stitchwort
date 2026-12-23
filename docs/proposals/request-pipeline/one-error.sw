-- pipeline.sw's two services with one error type for the whole application,
-- mapped once, where pipeline.sw has a type for each service (D4163). Only
-- what differs is here. Checks and runs today.
namespace OneError

import Std (Empty, List, Nat, Option)

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

type Response = { status: Nat, code: Text }

--| Every way any service of the application refuses, and the controllers'
--| own.
type AppError =
  | WeightRefused (grams: Nat)
  | NoDelivery (postcode: Text)
  | TooHeavyOffshore (grams: Nat)
  | UnknownZone (zone: Text)
  | BadBody (why: Text)
  | Unauthorized
  | Forbidden
  | NoSuchRoute

def AppError.toResponse: AppError → Response
  | WeightRefused _ => { status = 422, code = "weight_refused" }
  | NoDelivery _ => { status = 422, code = "no_delivery" }
  | TooHeavyOffshore _ => { status = 422, code = "too_heavy_offshore" }
  | UnknownZone _ => { status = 404, code = "unknown_zone" }
  | BadBody _ => { status = 400, code = "bad_body" }
  | Unauthorized => { status = 401, code = "unauthorized" }
  | Forbidden => { status = 403, code = "forbidden" }
  | NoSuchRoute => { status = 404, code = "no_such_route" }

def rateOf: Text → Option Nat := match some
  | "EH" => 4
  | "IV" => 7
  | "ZE" => 15

--| The type says "some application error": a reader can't tell from it that
--| a quote is never `UnknownZone` or `Forbidden`.
def QuoteService.quote (postcode: Text) (grams: Nat): {Throw AppError} Nat :=
  if grams == 0 ∨ grams > 30000 then throw (WeightRefused grams)
  else
    let Some rate := rateOf postcode else throw (NoDelivery postcode)
    if rate == 15 ∧ grams > 10000 then throw (TooHeavyOffshore grams) else 250 + rate * (grams / 100)

def RateService.rate (zone: Text): {Throw AppError} Nat :=
  let Some rate := rateOf zone else throw (UnknownZone zone)
  rate

--| The controllers call the services with no `calling` between them.
def QuoteController.quote (postcode: Text) (grams: Nat): {Throw AppError} Response :=
  let _ := QuoteService.quote postcode grams
  { status = 200, code = "ok" }

def RateController.rate (staff: Bool) (zone: Text): {Throw AppError} Response :=
  if staff then
    let _ := RateService.rate zone
    { status = 200, code = "ok" }
  else throw Forbidden

--| The one mapping, for every route.
def errorsToAnswers (prog: () → {Throw AppError | e} Response): {e} Response :=
  handle prog() with
    | return response => response
    | Throw.raise error, _ => error.toResponse

test "one mapping serves both services" :=
  [
        errorsToAnswers (() => QuoteController.quote "EH" 1200),
        errorsToAnswers (() => QuoteController.quote "ZE" 12000),
        errorsToAnswers (() => RateController.rate True "XX"),
        errorsToAnswers (() => RateController.rate False "EH")
      ].map .status
    == [200, 422, 404, 403]
