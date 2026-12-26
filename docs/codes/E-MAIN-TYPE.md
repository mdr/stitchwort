# E-MAIN-TYPE: `main` has a type that can't be run

`main` must be `() -> {IO} ()` or `() -> {IO} ExitStatus`, with either of `Fail` and `Partial` added to the row, or a pure `() -> ()`. Other abilities must be handled inside `main`: the disk by wrapping `main`'s body in `Files.onDisk` (`def main(): {IO} () := Files.onDisk (() => …)`), the clock and the environment by `Clock.real` and `Env.real`. Where the abilities are all that is wrong, the note names the library's function for each, and what goes outside it. The label shows the type found.
