# E-AUTO: Internal: a proof `auto` found doesn't fit

`auto` found a proof for an obligation and it doesn't fit the goal it was found for, which is a bug in `auto` and not in the program. A goal that `auto` can't prove at all is a different code (`E-AUTO-STUCK`, `E-AUTO-NONE` or `E-AUTO-FALSE`); this one is for a bug report with the program.
