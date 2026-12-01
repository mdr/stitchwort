# E-FAIL: A program stopped by `fail`

`fail msg` performs `Fail.stop`, which stops the run with that message instead of returning a value, so it is reported when a program runs rather than when a file is checked. `stitchwort run` prints `error: msg` and exits 1 for a `main` that leaves it unhandled; its result is `Empty`, so a handler of `Fail` can't resume with a value, and a program that wants to carry on returns a `Result` instead.
