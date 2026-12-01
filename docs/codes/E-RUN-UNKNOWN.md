# E-RUN-UNKNOWN: No such name in the project

`stitchwort run NAME` looks `NAME` up among the project's declarations, and there is none; the message suggests the nearest name when one is close (`Day.mian` gives `Day.main`). A name that is a namespace rather than a declaration gets a note to write the function's full name (`Day`, so `Day.main`). Check the spelling, and that the file it is in is one of the project's source files.
