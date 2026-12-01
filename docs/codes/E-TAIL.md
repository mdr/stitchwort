# E-TAIL: Not a tail call

Nothing emits this code: the string appears only in a test of the diagnostic renderer, which uses it to exercise notes repeated across a diagnostic. The check that a `@[tailrec]` definition only calls itself in tail position reports `E-TAILREC`, whose label says what waits on the call.
