# E-UNPARSED-BODY: The stand-in error for a body that didn't parse

When a declaration's body doesn't parse, the declaration gets a stand-in error with this code so that it has an identity and the declarations that use it name it, but it is never reported: the parser's own error is, at the same place, and what checking the rest found follows it. So a reader never sees this code; seeing it would mean a compiler bug.
