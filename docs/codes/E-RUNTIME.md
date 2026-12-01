# E-RUNTIME: An internal error while a program runs

Lowering a checked program to the machine (or specialising it) met something it didn't expect — a runtime value or a call shape that the elaborator shouldn't have produced — and the message says `internal error: …`. Nothing in checked code should reach it, so it points at a fault in the compiler or its runtime rather than in the program. Report it with the program that ran.
