-- expect-error: E-IMPORT-UNKNOWN
-- `Partial` is in no namespace, so a misspelling of it is told so.
import Std (IO, Partail)

def main(): {IO, Partail} () := IO.print "hello"
