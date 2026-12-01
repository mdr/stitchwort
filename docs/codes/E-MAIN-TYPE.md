# E-MAIN-TYPE: `main` has a type that can't be run

`main` must be `() -> {IO} ()` or `() -> {IO} ExitStatus`, with any of `Fail`, `Files` and `Partial` added to the row, or a pure `() -> ()`. Other abilities must be handled inside `main`. The label shows the type found.
