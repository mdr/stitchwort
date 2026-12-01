# E-PROPAGATE: The elaborator's application walk left implicit arguments unused

When an application is checked against an expected type, the elaborator walks its arguments to work out the result type first, then has to fill in the implicit arguments that walk left over. If any are left, the walk's view of the types and the real ones don't line up, which is a fault in the compiler rather than in the program. Nothing in the repository's examples or tests produces it; if you meet it, report it with the program that did.
