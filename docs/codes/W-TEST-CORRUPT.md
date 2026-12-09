# W-TEST-CORRUPT: A warning only a deliberately corrupt proof record gives

A test hook writes proof records with a warning their theorem never gave, so that tests can check that replaying a record shows the warning and that `check --verify-cache` reports the record as `E-CACHE-STALE`. The warning never comes from checking a program, so it appears only in the checker's tests.
