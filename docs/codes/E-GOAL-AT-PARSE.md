# E-GOAL-AT-PARSE: `goal --at` was given a file that doesn't parse

A file with a syntax error has no goal to report at any place, so `goal --at` prints the syntax errors instead, and with `--json` an error object under this code. Fix the syntax, then ask again.
