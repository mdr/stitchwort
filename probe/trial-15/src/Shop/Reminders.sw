namespace Shop.Reminders

-- The worker that sends one text message for each hire, the day before it ends, through Bird:
-- https://bird.com/docs/api/reference/create-sms-message (JSON, a bearer token, 202 when accepted),
-- https://bird.com/docs/api/idempotency (a key is remembered for about 3 hours),
-- https://bird.com/docs/api/errors (`{"error":{"type":…,"code":…,"name":…,"message":…}}`).
import Std (Clock, Date, Duration, Fail, IO, Instant, List, Nat, Option, Result, Sql, Text)
import Std.Http (Client, Origin, Path, Problem, Status)
import Std.Http.Method (Post)
import Std.Http.Problem (NotSent)
import Std.Sql.Clash (Taken)
import Shop.Api (Standing)
import Shop.Store (Hired, Hires, Progress, Reminder, Reminders, Shop)
import Shop.Store (..)

--| What we send. `text` is saved before the first try: a key that comes again with another body is an error of theirs.
@[json]
type Message = {
  to: Text,
  from: Text,
  text: Text,
  category: Text,
  reference: Text
}

--| Of what they answer we need nothing but that it is one of theirs.
@[json]
type Sent = { id: Text }

@[json]
type Fault = { code: Text, name: Text, message: Text }

@[json]
type Refused = { error: Fault }

def Paths.messages: Path Message := Path.from "v1" |> .at "sms" |> .at "messages" |> .body Message

--| Asks for the message. However often it is asked within three hours, it is one message: the key is the same.
def askBird (api: Origin) (reminder: Reminder): {Client} Result Sent Problem :=
  Client.call Post api Paths.messages
    {
      to = reminder.phone,
      from = "BikeHire",
      text = reminder.message,
      category = "transactional",
      reference = "hire-${reminder.hire}"
    }
    Sent
    (within := Duration.ofSeconds 3)
    (headers := [("idempotency-key", "hire-reminder/${reminder.hire}")])

--| The open hires that end the day after `today` and have no reminder yet.
def due (today: Date): Sql.Ordered Shop Hired Hired :=
  Hires.table.all
    |> .whereIs .standing Open
    |> .whereIs .ends (today.addDays 1)
    |> .whereNone Reminders.table.all Shop.hireOf.fromTarget
    |> .orderBy .id

def written (hired: Hired): Reminder := {
  hire = hired.id,
  phone = hired.phone,
  message = "Your bike hire ends on ${hired.ends}. Please bring the bike back that day.",
  until = hired.ends,
  tried = None,
  standing = Waiting
}

def saved (write: Sql.Write Shop): {Sql Shop, Fail} () := match write.save with
  | Ok _ => ()
  | Err why => Fail.fail "the database refused a write: ${why}"

--| Writes down that a message is to be sent. Its key is the hire's, so a hire never has two: `Taken` is another
--| worker that was quicker.
def note (hired: Hired): {Sql Shop, Fail} () := match (Reminders.table.insert (written hired)).save with
  | Ok _ => ()
  | Err (Taken _) => ()
  | Err why => Fail.fail "hire ${hired.id}: no reminder could be saved: ${why}"

@[allow "split-transaction"] -- the key of the reminders decides, whatever happened since
def noteDue (today: Date): {Client, Clock, Sql Shop, Fail} () := (due today).fetch.forEach (hired => note hired)

def waiting: Sql.Ordered Shop Reminder Reminder := Reminders.table.all |> .whereIs .standing Waiting |> .orderBy .hire

def settle (hire: Nat) (standing: Progress): Sql.Write Shop :=
  Reminders.table.set [Sql.to .standing standing] .hire (Sql.is hire)

def firstTried (hire: Nat) (tried: Option Instant): Sql.Write Shop :=
  Reminders.table.set [Sql.to .tried tried] .hire (Sql.is hire)

--| How long after the first try we may ask again. Bird remembers a key for about 3 hours.
def patience: Duration := Duration.ofHours 2

--| Writes down what came of asking. `Some` is a line for the log.
def answered (reminder: Reminder) (answer: Result Sent Problem): {Sql Shop, Fail} Option Text := match answer with
  | Ok _ =>
    saved (settle reminder.hire Accepted)
    None
  | Err (NotSent why asked) =>
    -- Nothing has arrived there, so if this was the first try there has been none.
    if reminder.tried == None then saved (firstTried reminder.hire None)
    Some "hire ${reminder.hire}: ${NotSent why asked}"
  | Err problem =>
    match problem.refusedWith Status.unprocessable Refused with
      | Ok refused =>
        saved (settle reminder.hire Progress.Refused)
        Some "hire ${reminder.hire}: they refuse the message: ${refused.error.code} ${refused.error.name}"
      | Err _ => Some "hire ${reminder.hire}: ${problem}"

--| Sends one reminder, if there is still use in it and it is safe.
@[allow "split-transaction"] -- a call can't be in a transaction; two workers that both send use the same key
def remind (api: Origin) (reminder: Reminder): {Client, Clock, Sql Shop, Fail} Option Text :=
  let now := Clock.now ()
  let late := match reminder.tried with
    | Some tried => now.since tried > patience
    | None => now.date > reminder.until
  if late then
    saved (settle reminder.hire Unsure)
    Some "hire ${reminder.hire}: given up, look for hire-${reminder.hire} at Bird"
  else
    if reminder.tried == None then saved (firstTried reminder.hire (Some now))
    answered reminder (askBird api reminder)

@[allow "split-transaction"] -- `remind` is safe to do twice
def round (api: Origin): {Client, Clock, Sql Shop, Fail} List Text :=
  noteDue (Clock.now ()).date
  waiting.fetch.filterMap (remind api)

def rounds (api: Origin): {Client, Clock, Sql Shop, IO, Partial} () :=
  match Fail.toResult (() => round api) with
    | Ok lines => lines.forEach IO.printError
    | Err why => IO.printError "this round: ${why}"
  Clock.pause (Duration.ofSeconds 2)
  rounds api
