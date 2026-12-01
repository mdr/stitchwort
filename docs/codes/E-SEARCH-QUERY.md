# E-SEARCH-QUERY: A search query that doesn't parse

`stitchwort search` reads its argument as a pattern in the expression syntax, with `_` for the parts to leave open, and this error is the parser's complaint about it. Write one term (or an equation between two, `f _ = _`), quoting it so the shell leaves it alone.
