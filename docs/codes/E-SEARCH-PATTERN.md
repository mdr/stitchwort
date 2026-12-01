# E-SEARCH-PATTERN: A search pattern that's only a hole

A search query is a pattern: a term with `_` for the parts you don't care about. A pattern that is a single hole (`_`, or something that computes to one such as `List.drop _ 0`) would match every declaration, so it is refused; so is a `_` written among a row's abilities, where `{Parse _ | _}` means "these and any others" and `{_}` means any at all. Give the pattern some structure — a name it mentions (`List.length _ = _`) or a type (`List _ → Nat`).
