# What stands beside a service's table, and what a start says of it (SW-8277, SW-8309)

`beside.sh` makes a throwaway server on 127.0.0.1 in the folder it is given, and stops it. For each case it changes a database by hand, starts the service of `../SW-8230/desk`, and sends it the same requests. Then it makes three of the changes as migrations of the program's own, and starts an older copy of the program beside one of them. Run it from the repo's root, with absolute paths:

```
nix shell --inputs-from . nixpkgs#postgresql -c sh $PWD/docs/reviews/SW-8277/beside.sh STITCHWORT STD WORK [PORT]
```

Printed [before](beside-before.txt) and [after](beside-after.txt), on PostgreSQL 18.6.

| Beside `bookings` | What happens | Before | After |
|---|---|---|---|
| A table that refers to it, unknown to the schema | A delete of a booking it refers to is a 500 (23503) | nothing said of it | a note |
| The same with `on delete cascade`, `set null` | The delete changes the other table's rows | nothing said of it | a note |
| The same from another schema | As the first | not mentioned at all | a note |
| A child table (`inherits`), known to the schema or not | A read gives its rows too, two with one key; a delete takes them from both | the service starts | a stop, which `accepted` passes |
| A partitioned `bookings` | No doubles, and a taken key is a 409 | a stop: not a plain table | the same stop, with its reason (since [SW-8342](../SW-8342/README.md) it is compared as a plain one) |
| A generated column, stored, or virtual and never null | An insert its expression fails for is a 500 | nothing said of it | a note |
| A generated column, virtual, that may be null | Nothing: an insert doesn't work it out | | no more is said |
| A column of a domain whose check refuses null, or its default | Every insert is a 500 (23514) | nothing said of it | a note that says every insert will fail; for a default, that it will if the check refuses it |
| A column of a domain that takes null | Nothing | | no more is said |

The start learns whether a domain takes null without an insert: `pg_input_is_valid('{NULL}', TYPE[])`, which PostgreSQL has had since 16. On 15 the note says that the insert fails *if* the check refuses null.

The cost is one catalogue query more in the same write. The figures at the end of both files were taken on a machine busy with other builds, so they swing: the query alone took 6 to 16 ms beside 15 to 25 ms for the other nine on this small database, and 13 to 34 ms beside 1.6 to 2.8 s with 300 tables. The third question, about a domain, is sent only when there is such a column.
