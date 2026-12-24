# E-UNKNOWN-THEOREM: A theorem `--only` names that isn't there

`stitchwort check --only NAME…` checks just the theorems it names, and each name must be a theorem of one of the namespaces being checked, written in full (`Day.solveCorrect`), or of one of the files, if it is given files. This error says a name isn't one: it suggests the nearest theorem, or says the declaration isn't a theorem, and a hint points out that a namespace goes as the target rather than as `--only`. A name under a theorem's own name gets `E-PROOF-PRIVATE` instead, since a proof's helpers are private to it.
