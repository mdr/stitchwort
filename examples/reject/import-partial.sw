-- expect-error: E-IMPORT-UNKNOWN
-- `Partial` is written in rows beside `IO` and `Fail`, which are
-- imported, but it is the language's own: the error says to leave it out.
import Std (IO, Partial)

def countdown: Nat -> {Partial} Nat
  | 0 => 0
  | n => countdown (n - 1)

def main(): {IO, Partial} () := IO.print "${countdown 3}"
