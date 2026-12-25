# A service beside a partitioned table (SW-8342)

`partitioned.sh` makes a throwaway server on 127.0.0.1 in the folder it is given, and stops it. For each case it splits the desk's `bookings` (`../SW-8230/desk`) in another way, starts the service, and sends it the same requests. Run it from the repo's root, with absolute paths:

```
nix shell --inputs-from . nixpkgs#postgresql -c sh $PWD/docs/reviews/SW-8342/partitioned.sh STITCHWORT STD WORK [PORT]
```

[What it printed](partitioned-output.txt), on PostgreSQL 18.6.

| `bookings` | At the start |
|---|---|
| Split by its key, with or without a default partition, by range or by hash, in one level or two | goes on; a note where a row may find no partition |
| Its key wider than the schema's, as PostgreSQL asks when it is split by another column | stops |
| One partition alone has a unique index, a constraint, a trigger, or a column that is never null | stops |
| One partition alone has a check | goes on, with a note |
| A trigger on the table | stops, once, as on a plain table |
| Referred to by a table the schema doesn't have, or one of its partitions is | goes on, with a note |
| A view | stops, as before |
| The schema names a partition, and not the table | goes on, with a note; before, without one |
| The schema names both | stops |

Before, every partitioned table stopped as "not as a plain table". Who accepted that line keeps it without harm: a line that names no stop does nothing.

**Rows that move.** A partition key must be part of the table's key, so for a table that starts, a row moves only when its key changes. `probe.sh` has two `psql` sessions meet at such a row, and [prints](probe-output.txt) the codes. An update, a move, a delete, or a new row that refers to it, waiting on a transaction that moved it: always 40001, under Serializable and under Read Committed. The library runs a 40001 again already. `moved.sw` counts on one row and moves it, 300 turns beside another connection that does the same: in each of three rounds every turn was saved and no count was lost, with 190 to 280 of the server's 40001 on the way.

In that output the other connection was stopped by hand after each round, since it ignored the signal the script sent. The script sends another now, which hasn't been run.

**While the service runs.** A partition detached takes its rows with it, and one attached brings them, between one request and the next. The start is not asked again until the service next connects.
