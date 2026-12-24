# E-WEB-HOST: A program that must listen on a port can't run in the playground

The playground runs a program in the browser, which has no sockets. A program whose `main` reaches a definition that can perform `net.listen` (`Net.real`, so `Http.serve` too, or `IO.host` with that name) is refused before anything runs; the label names the definition and the operation, and says what the operation does. Run it on your own machine with `stitchwort run`. Its tests run in the playground as anywhere, and so does a `main` that gives the service scripted callers with `Net.scripted`.

Only an operation a program is no use without is refused this way. One that it may never perform (`Clock.pause`, in a branch not taken) is left to run, and stops the run when it is performed: "this runner can't perform `clock.pause`, which waits for a length of time".
