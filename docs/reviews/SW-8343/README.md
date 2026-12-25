# What the schema command can't write down (SW-8343)

`written.sh` adds a migration to the desk (`../SW-8230/desk`), makes the schema file again, runs the migrations and starts the service, on a throwaway server on 127.0.0.1. Run it from the repo's root, with absolute paths:

```
nix shell --inputs-from . nixpkgs#postgresql -c sh $PWD/docs/reviews/SW-8343/written.sh STITCHWORT STD WORK [PORT]
```

[What it printed](written-output.txt), on PostgreSQL 18.6.

| The migration | The schema file | The service |
|---|---|---|
| adds a generated column, stored or virtual | leaves it out, and says why and what to do | starts, with a note, and saves rows |
| makes that column unique as well | leaves out both, and says a service stops for it | stops |
| then drops the unique constraint | as in the first row | starts |
| makes a table that inherits from `bookings` | writes it as a table of its own, and says a service stops for it | stops |
| then parts the two (`no inherit`) | says nothing more | starts |

Before, a generated column was written as any other, nothing was said, and the service stopped at its start: making the schema file again, as the stop advised, gave the same stop.

That the column is left out is a provisional choice. The library's writes give every column of a table, and a column that can be read and never written would be a feature of its own.
