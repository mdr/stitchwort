# E-RUN-TYPE: A `run` target that can't be run

`stitchwort run NAME` in a project runs a function that takes `()` and returns `()`, with abilities among `IO`, `Fail` and `Partial` (`() -> {IO} ()`, say); other abilities are handled inside it, the disk by `Files.onDisk`. A name whose type is anything else — `Day.solve`, taking a list and returning a number — is refused, and so is a name that isn't a function at all. Run a `main` of the right type, or wrap the function in one.
