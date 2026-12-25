# Old nulls, a key over a generated column, a reference to a split partition (SW-8369)

`keys.sh` makes a throwaway server on 127.0.0.1 in the folder it is given, and stops it. For each case it asks the schema command and the start (`start.sw`) what they say, and the server what it does. Run it from the repo's root, with absolute paths:

```
nix shell --inputs-from . nixpkgs#postgresql -c sh $PWD/docs/reviews/SW-8369/keys.sh STITCHWORT STD WORK [PORT]
```

[What it printed](keys-output.txt), on PostgreSQL 18.6. On 17 (`nixpkgs#postgresql_17`), where `not null … not valid` is a syntax error, the start stops for the column that may be null, and the cases of keys and partitions print the same (but for the error at `virtual`, which is new in 18 too). The schema shown under `generated_virtual_key` is the case before's: the command wrote none.

| In the database | What it does | The schema command | The start |
|---|---|---|---|
| a `not null` that is `not valid` (new in 18) | `attnotnull` is true; a new null is refused, and an old one stays | writes the column as never null, and says a service stops for it | stops, until `validate constraint` |
| a stored generated column in the primary key (a virtual one is refused) | keeps the key | leaves the column out, keeps the key, and says no table value fits | a note with the same words; under the stop, if the schema has another key |
| a reference to a partition that is itself split | refuses to move any row of that partition to another, one nothing refers to as well | nothing | a note, with the reference's |

The key is kept in the schema, where a unique constraint over a generated column is left out. Without it, a service that leaves the table alone would stop at its start; and with or without it, no table value fits.

A partition can't have a `not valid` `not null` of its own where the table's is valid: PostgreSQL refuses to attach one.
