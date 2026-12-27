namespace Tracking.Desk

-- The shop's other program: a command for the people at the desk.
import Std (Clock, Env, Fail, IO, List, Net, Option, Result, Text)
import Std.Http (Client, Origin, Problem)
import Tracking.Api (Desk, Line, NoParcel, Wanted)
import Tracking.Carrier (Standing)

--| Every parcel in a state, from all the pages.
def all (service: Origin) (status: Option Standing): {Client, Fail} List Line :=
  match Client.pages (most := 100) (after => Desk.parcels.call service { status, after }) (.parcels) (.next) with
    | Ok lines => lines
    | Err unfinished => Fail.fail unfinished.describe

def Line.shown (line: Line): Text := "${line.number} ${Standing.spelling.word line.status} (${line.message})"

def main (): {IO, Fail} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let service := Origin.fromEnv "PARCELS_URL"
      Client.overNet (() =>
        match IO.args () with
          | ["sync"] =>
            match Desk.sync.call service () with
              | Ok synced =>
                IO.print "${synced.saved} saved"
                synced.passedOver.forEach IO.print
              | Err problem => problem.fail
          | ["list"] => (all service None).forEach (line => IO.print line.shown)
          | ["list", word] => (all service (Some (Standing.spelling.read word))).forEach (line => IO.print line.shown)
          | ["show", number] =>
            match Desk.parcel.call service number with
              | Ok (Ok found) =>
                IO.print found.parcel.shown
                found.notes.forEach (note => IO.print "  ${note.written}: ${note.body}")
              | Ok (Err _) => Fail.fail "no parcel ${number}"
              | Err problem => problem.fail
          | ["note", number, body] =>
            match Desk.note.call service (number, { body }) with
              | Ok (Ok _) => IO.print "noted"
              | Ok (Err _) => Fail.fail "no parcel ${number}"
              | Err problem => problem.fail
          | _ => Fail.fail "say sync, list [STATUS], show NUMBER or note NUMBER TEXT"))))
