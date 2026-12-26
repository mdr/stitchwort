-- expect-error: E-UNKNOWN-NAME
-- Names below the library's first level, written from their last namespace.
-- `Std.Path` is a type too, but has no `from`: that import isn't offered.
def main(): {IO} () := Std.Net.real (() => Std.Clock.real (() => Client.overNet (() => IO.print "asked")))

def up: Std.Http.FixedPath := Path.from "up"
