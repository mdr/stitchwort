# E-FORMAT-INTERNAL: Internal: the formatter wouldn't print the file

The formatter's own check found that what it printed wasn't the same program, or it couldn't print the tree, so it left the file unchanged rather than write something different. `stitchwort fmt` reports it as `formatter bug in FILE: …`, and the playground reports the code itself; it is a bug in the formatter, so report it with the file.
