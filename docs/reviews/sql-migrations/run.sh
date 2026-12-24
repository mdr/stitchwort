#!/bin/sh
# Shows the migrations command at work against a throwaway PostgreSQL on
# 127.0.0.1 (SW-8001). PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/sql-migrations/run.sh STITCHWORT WORK [PORT]
#
# STITCHWORT is the compiler's binary and WORK a folder that doesn't exist
# yet (the server's files and copies of the migrations; delete it
# afterwards); PORT defaults to 55801. The server is stopped by its own
# pg_ctl. What it prints is output.txt.
set -u
stitchwort=$1
work=$2
port=${3:-55801}
here=$(cd "$(dirname "$0")" && pwd)
command="$here/parcels/migrate.sw"

mkdir -p "$work"
initdb -D "$work/data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$work/data" -l "$work/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk post
createdb -h 127.0.0.1 -p "$port" -U desk cases
sql() { psql -h 127.0.0.1 -p "$port" -U desk -X -q -A -t "$@"; }
migrate() { "$stitchwort" run "$command" -- "$@" 2>&1; echo "(exit $?)"; }

echo "server: $(sql -d post -c 'show server_version')"

echo
echo "== the schema file, written twice from the same migrations: the same bytes"
migrate schema 127.0.0.1 "$port" desk "$here/parcels/migrations" "$work/Schema1.sw" Post
migrate schema 127.0.0.1 "$port" desk "$here/parcels/migrations" "$work/Schema2.sw" Post
cmp "$work/Schema1.sw" "$work/Schema2.sw" && echo "the two files are the same"
cmp "$work/Schema1.sw" "$here/parcels/src/Post/Schema.sw" && echo "and the same as the one in the repository"
echo "scratch databases left on the server: $(sql -d post -c "select count(*) from pg_database where datname like 'stitchwort_scratch%'")"

echo
echo "== a live database: the first migration only, then again, then the second"
mkdir "$work/live"
cp "$here/parcels/migrations/0001_parcels.sql" "$work/live/"
migrate apply 127.0.0.1 "$port" desk post "$work/live"
migrate apply 127.0.0.1 "$port" desk post "$work/live"
cp "$here/parcels/migrations/0002_sender.sql" "$work/live/"
migrate apply 127.0.0.1 "$port" desk post "$work/live"
echo "recorded:"
sql -d post -c "select number, file, left(hash, 12) from stitchwort_migrations order by number"

echo
echo "== a migration that has run is changed: refused"
echo "alter table couriers add column phone text;" >> "$work/live/0001_parcels.sql"
migrate apply 127.0.0.1 "$port" desk post "$work/live"
cp "$here/parcels/migrations/0001_parcels.sql" "$work/live/"

echo
echo "== a new file numbered before one that has run, and a file that is gone: refused"
mv "$work/live/0002_sender.sql" "$work/0002_sender.sql"
echo "create table early (id bigint primary key);" > "$work/live/0000_early.sql"
echo "create table late (id bigint primary key);" > "$work/live/0003_late.sql"
migrate apply 127.0.0.1 "$port" desk post "$work/live"
rm "$work/live/0000_early.sql" "$work/live/0003_late.sql"
mv "$work/0002_sender.sql" "$work/live/0002_sender.sql"

echo
echo "== another runner holds the lock: refused, nothing run"
echo "create table late (id bigint primary key);" > "$work/live/0003_late.sql"
sql -d post -c "select pg_advisory_lock(5718273645001)" -c "select pg_sleep(6)" > /dev/null &
holder=$!
sleep 2
migrate apply 127.0.0.1 "$port" desk post "$work/live"
wait "$holder"
echo "and once the other has finished:"
migrate apply 127.0.0.1 "$port" desk post "$work/live"

echo
echo "== a file that fails part way: nothing of it is kept, and it is not recorded"
migrate apply 127.0.0.1 "$port" desk cases "$here/cases/fails"
echo "tables: $(sql -d cases -c "select string_agg(relname, ', ' order by relname) from pg_class c join pg_namespace n on n.oid = c.relnamespace where n.nspname = 'public' and c.relkind = 'r'")"
echo "recorded: $(sql -d cases -c "select string_agg(file, ', ' order by number) from stitchwort_migrations")"

echo
echo "== a file of over 30 seconds is waited for (SW-8154)"
createdb -h 127.0.0.1 -p "$port" -U desk slow
migrate apply 127.0.0.1 "$port" desk slow "$here/cases/slow"

echo
echo "== the server ends the connection under a file that would take five minutes: noticed at once"
createdb -h 127.0.0.1 -p "$port" -U desk stops
(sleep 45; sql -d post -c "select pg_terminate_backend(pid) from pg_stat_activity where datname = 'stops'" > /dev/null) &
stopper=$!
migrate apply 127.0.0.1 "$port" desk stops "$here/cases/stops"
wait "$stopper"

echo
echo "== a constraint judged at the end refuses what the statements did (SW-8155)"
createdb -h 127.0.0.1 -p "$port" -U desk end
migrate apply 127.0.0.1 "$port" desk end "$here/cases/end"

echo
echo "== a column whose type is a domain with a default has a default (SW-8156)"
migrate schema 127.0.0.1 "$port" desk "$here/cases/domains" "$work/Domains.sw"

echo
echo "== a column whose domain is never null, or is made from one that is, must be given (SW-8170)"
migrate schema 127.0.0.1 "$port" desk "$here/cases/needed" "$work/Needed.sw"

echo
echo "== moments and days are in the schema file, and a timestamp without a zone is not (SW-8146)"
migrate schema 127.0.0.1 "$port" desk "$here/cases/times" "$work/Times.sw"
grep -E '^import|name = ' "$work/Times.sw"

echo
echo "== create index concurrently beside another statement: refused before anything runs"
createdb -h 127.0.0.1 -p "$port" -U desk beside
migrate apply 127.0.0.1 "$port" desk beside "$here/cases/beside"

echo
echo "== what a schema file can't say is reported, and written in it as comments"
migrate schema 127.0.0.1 "$port" desk "$here/cases/odd" "$work/Odd.sw"
cat "$work/Odd.sw"

echo
echo "== create index concurrently alone in its file, on a live database"
createdb -h 127.0.0.1 -p "$port" -U desk odd
migrate apply 127.0.0.1 "$port" desk odd "$here/cases/odd"
echo "the index is valid: $(sql -d odd -c "select indisvalid from pg_index where indexrelid = 'pets_name'::regclass")"

pg_ctl stop -m fast -D "$work/data" > /dev/null
