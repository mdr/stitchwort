# Foreign keys and checks that don't hold every row (SW-8357, SW-8358)

`keys.sh` makes a throwaway server on 127.0.0.1 in the folder it is given, and stops it. For each case it asks the schema command and the start (`start.sw`) what they say. Run it from the repo's root, with absolute paths:

```
nix shell --inputs-from . nixpkgs#postgresql -c sh $PWD/docs/reviews/SW-8357/keys.sh STITCHWORT STD WORK [PORT]
```

[What it printed](keys-output.txt), on PostgreSQL 18.6.

| In the database | It refuses | The schema command | The start, if the schema has it | If it doesn't |
|---|---|---|---|---|
| a reference `not enforced` | nothing, and `on delete cascade` does nothing | leaves it out, and says why | stops | a note |
| a reference `not valid` | a new row that points at nothing, and a delete of a row pointed at; a row from before may point at nothing | writes it, and says a service stops for it | stops, until `validate constraint` | stops, as for any reference |
| a check `not enforced` | nothing | leaves it out, and says why | a note | a note |
| a check `not valid` | a new row that breaks it, and a change of an old one that leaves it broken | writes it, and says why | a note | a note |

A reference stops because the model has no state in which a row points at nothing. A check doesn't, because the model knows no checks.

Neither says anything of a constraint `not valid` once another holds every row to the same reference.

The text of the constraint says which it is (`pg_get_constraintdef` ends in `NOT ENFORCED` or `NOT VALID`), since the column that does, `conenforced`, isn't there before PostgreSQL 18.
