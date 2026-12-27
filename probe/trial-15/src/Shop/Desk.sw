namespace Shop.Desk

-- The shop's other program, at the counter. It makes its calls from the same definitions as the service.
import Std (Clock, Date, Env, Fail, IO, List, Nat, Net, Option, Result, Secret, Text)
import Std.Http (Client, Origin, Problem)
import Std.Json.Replace (LeftOut, Value)
import Shop.Api (Api, Hire, Refusal)

def Hire.line (hire: Hire): Text :=
  "hire ${hire.id}: bike ${hire.bike}, ${hire.customer}, ${hire.from} to ${hire.to}, ${hire.standing}"

def said (answer: Result (Result Hire Refusal) Problem): Text := match answer with
  | Ok (Ok hire) => hire.line
  | Ok (Err refusal) => "refused: ${refusal.message}"
  | Err problem => "${problem}"

def free (shop: Origin) (from to: Date): {Client, IO, Fail} () :=
  match Api.free.call shop { from = Some from, to = Some to } with
    | Ok bikes => bikes.forEach (bike =>
      let weather := match bike.weather with
        | Some weather => weather.high
        | None => "no forecast"
      IO.print "bike ${bike.bike}, ${bike.name}: ${weather}")
    | Err problem => problem.fail

def number (text: Text): {Fail} Nat := text.toNat.orFail "expected a number, got ${text}"

def date (text: Text): {Fail} Date := (Date.read text).orFail "expected a day such as 2027-01-04, got ${text}"

def run (shop: Origin) (args: List Text): {Client, IO, Fail} () := match args with
  | ["free", from, to] => free shop (date from) (date to)
  | ["hire", bike, customer, phone, from, to] =>
    IO.print (said (Api.hire.call shop { bike = number bike, customer, phone, from = date from, to = date to }))
  | ["back", id] =>
    IO.print (said (Api.change.call shop (number id, { from = LeftOut, to = LeftOut, returned = Value True })))
  | ["until", id, to] =>
    IO.print (said (Api.change.call shop (number id, { from = LeftOut, to = Value (date to), returned = LeftOut })))
  | ["list"] =>
    match Client.pages (most := 100) (after => Api.hires.call shop after) (.hires) (.next) with
      | Ok hires => hires.forEach (hire => IO.print hire.line)
      | Err unfinished => Fail.fail "the list isn't whole"
  | _ => Fail.fail "say free FROM TO, hire BIKE NAME PHONE FROM TO, back HIRE, until HIRE DAY or list"

def main (): {IO, Fail} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let shop := Origin.fromEnv "SHOP_URL"
      let token := (Secret.fromEnv "SHOP_TOKEN").orFail "SHOP_TOKEN: not set"
      Client.overNet (() => Client.signedIn shop token (() => run shop (IO.args ()))))))
