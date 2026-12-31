-- The command line: `ledger balance|register|check|print`.
namespace Ledger.Command
import Ledger (..)
import Std (Args, Date, ExitStatus, Files, IO, List, Text)

--| A day given to `--from` or `--to`.
type Day = new Date

instance Day.instArgsValue: Args.Value Day := {
  read = text => (Date.read text).map Day |> .toResult "a date such as 2026-12-31",
  show = .value.text,
  metavar = "DATE"
}

type Options = { from: Option Day, to: Option Day, words: List Text }

def program: Args.Program :=
  { name = "ledger", about = "A small club's books. COMMAND is balance, register ACCOUNT, check or print." }

def options: Args.Spec Options :=
  Args.Spec.start ((from to: Option Day) (words: List Text) => ({ from, to, words }: Options))
    |> .and (Args.optional "from" (help := "Leave out entries before this day."))
    |> .and (Args.optional "to" (help := "Leave out entries after this day."))
    |> .and (Args.arguments "COMMAND FILE" (atLeast := 1) (help := "What to do, and the files to read."))

def Options.period (options: Options): Period := { from = options.from.map .value, to = options.to.map .value }

--| Reads the files that can be read; the others are problems of their own.
def load (files: List Text): {Files, IO} Option Books :=
  let read := files.map (file =>
    match Files.read file.toPath with
      | Ok text => Some (file, text)
      | Err error =>
        IO.printError "${error}"
        None)
  let books := booksOf read.somes
  books.problems.forEach (problem => IO.printError problem.text)
  if books.problems.isEmpty && read.all .isSome then Some books else None

--| Status 1 when a file has a mistake, and then no report, which would leave it out.
def report (files: List Text) (lines: Books → List Text): {Files, IO} ExitStatus :=
  if files.isEmpty then misused "expected a file to read"
  else
    match load files with
      | None => ExitStatus.failure
      | Some books =>
        (lines books).forEach IO.print
        ExitStatus.success

def misused (message: Text): {IO} ExitStatus :=
  IO.printError "ledger: ${message}"
  IO.printError "Run 'ledger --help' for more."
  Args.misuse

def run (options: Options): {Files, IO} ExitStatus :=
  let kept := (books: Books) => options.period.keep books.entries
  match options.words with
    | ["balance", ..files] => report files (balanceReport ∘ kept)
    | ["register", name, ..files] =>
      match Account.read name with
        | Some account => report files (books => registerReport (kept books) account.path)
        | None => misused "expected an account such as assets:bank, got '${name}'"
    | ["check", ..files] => report files (_ => [])
    | ["print", ..files] => report files (books => printed books.declared.toList (kept books))
    | [other, .._] => misused "expected balance, register, check or print, got '${other}'"
    | [] => misused "expected balance, register, check or print"

def main(): {IO} ExitStatus := Args.runStatus program options (options => Files.onDisk (() => run options))
