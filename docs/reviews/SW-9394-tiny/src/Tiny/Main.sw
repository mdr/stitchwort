-- The command line: `tiny run FILE`, `tiny run --machine FILE`,
-- `tiny compile FILE`, `tiny format FILE`.
namespace Tiny.Cli
import Std (Args, ExitStatus, Fail, Files, IO, List, Nat, Result, Text)
import Tiny (..)

type Options = { machine: Bool, plain: Bool, limit: Nat, arguments: List Text }

def about: Args.Program := { name = "tiny", about = "Runs, compiles or formats a program of the Tiny language." }

def options: Args.Spec Options :=
  Args.Spec.start ((machine plain: Bool) (limit: Nat) (arguments: List Text) =>
    ({ machine, plain, limit, arguments }: Options))
    |> .and (Args.flag "machine" (help := "Compile, and run the code on the stack machine."))
    |> .and (Args.flag "plain" (help := "Leave out the optimiser."))
    |> .and (Args.option "limit" (default := 1000000000) (help := "Turns of a loop, or steps of the machine, at most."))
    |> .and (Args.arguments "run|compile|format FILE" (atLeast := 2) (help := "What to do, and the program."))

def TypeError.text: TypeError → Text
  | Mismatch wanted found at => "expected ${wanted.text}, but `${at.text}` is ${found.text}"
  | NeverSet name => "nothing assigns the variable ${name} before this"
  | MaybeUnset name => "the variable ${name} may have no value here: only some of the ways here assign it"
  | KindChanged name before after => "the variable ${name} is ${before.text}, and can't become ${after.text}"

def load (path: Text): {Files, Fail} Program :=
  let source := (Files.read path.toPath).mapError (error => "${error}") |> .orFail
  let program := Fail.context path (() => Program.parse source)
  match program.check with
    | Ok _ => program
    | Err error => Fail.fail "${path}: ${error.text}"

def report (printed: List Value) (error: Option Text): {IO, Fail} () :=
  printed.reverse.forEach (value => IO.print value.text)
  match error with
    | None => ()
    | Some message => Fail.fail message

def Crash.text: Crash → Text
  | Error error => error.text
  | Broken => "the machine's code is broken"

def execute (options: Options) (program: Program): {IO, Fail} () :=
  if options.machine then
    match Machine.start.run (Stmt.compileAll program).toArray options.limit with
      | Completed machine => report machine.printed None
      | Failed crash printed => report printed (Some crash.text)
      | OutOfSteps printed => report printed (Some "the machine ran out of steps")
  else
    match Stmt.runAll program options.limit State.start with
      | Finished state => report state.printed None
      | Stopped error printed => report printed (Some error.text)

-- Jumps are shown with the line they go to.
def Instr.text (instr: Instr) (at: Nat): Text := match instr with
  | Push v => "push ${v.text}"
  | Load name => "load ${name}"
  | Store name => "store ${name}"
  | Operate op => "op ${op.symbol}"
  | Flip => "not"
  | Jump over => "jump ${at + 1 + over}"
  | JumpBack back => "jump ${at - back}"
  | JumpIfFalse over => "jump if false ${at + 1 + over}"
  | Write => "print"

def perform (options: Options): {IO, Fail, Files} () :=
  let prepared := (path: Text) =>
    let program := load path
    if options.plain then program else Stmt.optimiseAll program
  match options.arguments with
    | ["run", path] => execute options (prepared path)
    | ["compile", path] =>
      (Stmt.compileAll (prepared path)).withIndex.forEach ((at, instr) => IO.print "${at}: ${instr.text at}")
    | ["format", path] => IO.write (prepared path).text
    | _ => Fail.fail "expected run, compile or format, and one file"

def main(): {IO, Fail} ExitStatus := Args.run about options (given => Files.onDisk (() => perform given))
