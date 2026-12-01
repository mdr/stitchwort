# E-FILE-MODE: A file of a project checked on its own used the project

A single file is checked with only the standard library, so one that names another namespace of its project is refused: as a file on its own it can't see that namespace. Check the namespace instead, as the note says, `stitchwort check Name`, so the project's other namespaces are loaded too.
