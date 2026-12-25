# SW-8316: the ticket shop of the fourth trial

The whole program is here, each file with `.txt` after its name so that no
tool takes it for a project of this repository, and beside it three small files that
[fourth-database-trial.md](../fourth-database-trial.md) quotes (`column`,
`handler`, `i1`). To check it as a project, from this folder, with `T` a folder
that doesn't exist yet:

```sh
mkdir -p "$T/migrations"
cp 0001_theatre.sql 0002_stage.sql "$T/migrations/"
for name in Schema Shop Rules Service Migrate Tests; do
  mkdir -p "$T/src/Theatre/$name"
  cp "$name.sw.txt" "$T/src/Theatre/$name/$name.sw"
done
echo 'sources: [src]' > "$T/stitchwort.yaml"
cd "$T" && stitchwort check && stitchwort test
```

`Schema.sw` was written by `Sql.Migrate` from the two migrations; writing it
again needs a PostgreSQL.
