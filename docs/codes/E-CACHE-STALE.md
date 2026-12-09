# E-CACHE-STALE: A check-cache entry that isn't what checking the program gives

With `check --verify-cache`, every namespace and every proof is elaborated from source and compared with what the check cache holds for it. An entry or proof record that differs is an error: a plain check would have replayed it instead, so its diagnostics could be wrong. Check again with `--no-cache`, which reads nothing from the cache. A stale entry or record is a bug in the cache or the checker, so report it with the program and the cache.
