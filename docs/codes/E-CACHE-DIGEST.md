# E-CACHE-DIGEST: The check cache holds an entry that doesn't match its digest

A namespace loaded from the check cache holds something other than the interface digest it was stored under, so namespaces keyed to that digest may have been loaded from entries they don't fit. Check again with `--no-cache` to check the program itself; a digest that misses something is a compiler bug, so report it with the program.
