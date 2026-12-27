namespace Gym.Desk
-- The gym's other program, a front desk: it calls the service by the same definitions that the service answers by.
import Std (Clock, Date, Duration, Fail, List, Nat, Option, Result, Text)
import Std.Http (Client, Origin, Problem)
import Gym.Api (Calls, Standing, ToPay)

--| Books a place. While the service has no address to pay at it is asked again: a second request for a class is
--| given the place that the first one holds.
def Desk.book (gym: Origin) (class tries: Nat): {Client, Clock} Result ToPay Problem :=
  match tries, Calls.book.call gym class (within := Duration.ofSeconds 10) with
    | Succ left, Err problem if problem.isOutage =>
      Clock.pause (Duration.ofSeconds 2)
      Desk.book gym class left
    | _, answer => answer

--| Runs one command, and gives the lines to print.
def Desk.run (gym: Origin) (words: List Text): {Client, Clock, Fail} List Text := match words with
  | ["classes", from] =>
    let page := Calls.classes.callOrFail gym { from = Date.read from, after = None }
    page.classes.map (class => "${class.id} ${class.name} ${class.starts} ${class.cents} free ${class.free}")
  | ["book", class] =>
    let toPay := match Desk.book gym (class.toNat.orFail "book: expected a class's number") 5 with
      | Ok toPay => toPay
      | Err problem => problem.fail
    ["booking ${toPay.booking}: pay at ${toPay.pay}"]
  | ["cancel", booking] =>
    let done := Calls.cancel.callOrFail gym (booking.toNat.orFail "cancel: expected a booking's number")
    ["booking ${booking}: ${Standing.spelling.word done.standing}"]
  | ["mine"] => (Calls.mine.callOrFail gym ()).map (booking =>
    "${booking.id} class ${booking.class} ${Standing.spelling.word booking.standing}")
  | _ => Fail.fail "desk: say `classes DAY`, `book CLASS`, `cancel BOOKING` or `mine`"
