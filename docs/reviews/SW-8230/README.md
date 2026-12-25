# A service beside PostgreSQL's own constraints (SW-8230)

Each script makes a throwaway server on 127.0.0.1 in the folder it is given, and stops it. Run them from the repo's root, with an absolute path for the standard library:

```
nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8230/taken.sh STITCHWORT STD WORK [PORT]
```

| Script | What it asks | Printed |
|---|---|---|
| `taken.sh` | For each way PostgreSQL gives an insert no row: does the service start, and is the insert `Taken`? The program is `../sql-over-postgres/taken.sw` | [before](taken-before.txt), [after](taken-after.txt) |
| `constraints.sh` | The service `desk/` beside a check, a check it doesn't know and an exclusion constraint | [before](constraints-before.txt), [after](constraints-after.txt) |
| `gap.sh` | Inserts of a key that another connection takes and gives back as fast as it can | below |
| `ahead.sh` | SW-8232: an old copy of the service after each migration of `changes/`, as it connects again and as another starts | [before](ahead-before.txt) (four of them), [after](ahead-after.txt); since SW-8277 it goes on beside 11 and 12 too, with a note |

`gap.sh` is about the moment between an insert that gave no row and the question whether a row shares its key. If the row in the way goes in that moment, the insert must not be told as refused by a hidden rule. 2,000 inserts each, one run before and three after, the third on the tree of batch 55:

| | saved | `Taken` | failed | 40001s |
|---|---|---|---|---|
| alone, before | 921 | 1079 | 0 | 201 |
| alone, after | 1256, 1461, 1259 | 744, 539, 741 | 0, 0, 0 | 239, 164, 388 |
| in a transaction, before | 1877 | 123 | 0 | 594 |
| in a transaction, after | 1988, 1822, 1780 | 12, 178, 220 | 0, 0, 0 | 19, 719, 776 |

The figures swing with how the two programs fall together, so they show no trend. All 883 conflicts in the server's log of the second run after the change were "could not serialize access due to concurrent update", met at the insert itself. None was a read/write dependency, the only kind the new question could add. So were all 795 in the log before the change. (The first run's log after it was not kept.)
