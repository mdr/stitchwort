#!/bin/sh
# A rule in a table's declaration, `.withCheck` (SW-8279), on the model and on
# a throwaway PostgreSQL on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8279/checks.sh STITCHWORT STD WORK [PORT]
#
# WORK is a folder that doesn't exist yet. checks-output.txt is what it prints.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55992}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work" && cd "$work" || exit 1
initdb -D data -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
trap 'pg_ctl stop -m immediate -D "$work/data" > /dev/null 2>&1' EXIT
pg_ctl start -w -D data -l server.log \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
sql() { psql -q -At -h 127.0.0.1 -p "$port" -U desk "$@"; }
# database NAME CONSTRAINTS ROW...
database() {
  sql -d postgres -c "create database $1"
  sql -d "$1" -c "create table bookings (id bigint generated always as identity primary key, room bigint not null, starts bigint not null, ends bigint not null $2)"
}
program() { "$stitchwort" run --std-dir "$std" "$here/checks.sw" -- "$port" "$@" 2>&1 | grep -v "^note: checking"; }

echo "== the database has the same check"
database same ", constraint ends_after_start check (starts < ends)"; program same all
echo "== the database has no check: the program keeps the rule, and is told so"
database none ""; program none all
echo "== the database's check is stricter: a failure, with its name"
database stricter ", constraint ends_after_start check (starts + 1 < ends)"; program stricter all
echo "== the database has a check that no table declares"
database other ", constraint ends_after_start check (starts < ends), constraint small_room check (room < 5)"; program other all
for name in same none; do
  echo "== a rival moves the end between the read and the write ($name)"
  sql -d $name -c "truncate bookings restart identity" -c "insert into bookings (room, starts, ends) values (1, 5, 30)"
  sql -d $name > /dev/null << SQL
create extension dblink;
create function rival() returns text language sql as \$\$
  select dblink_exec('host=127.0.0.1 port=$port dbname=$name user=desk options=''-c default_transaction_isolation=serializable''',
    'update bookings set ends = 10 where id = 1 and ends = 30') \$\$;
SQL
  program $name between
  sql -d $name -c "select '  the row: ' || starts || ' to ' || ends from bookings"
done
echo "== two programs, each write keeping the rule alone and both breaking it, 300 rows, no check in the database"
sql -d none -c "truncate bookings restart identity" \
  -c "insert into bookings (room, starts, ends) select 1, 5, 30 from generate_series(1, 300)"
program none starts 300 > one.txt & one=$!
program none ends 300 > two.txt
wait $one
grep -hv note one.txt two.txt
sql -d none -c "select '  rows that break the rule: ' || count(*) from bookings where starts >= ends" \
  -c "select '  rows changed by one of the two: ' || count(*) from bookings where (starts = 20) <> (ends = 10)"
echo "  conflicts PostgreSQL refused: $(grep -c 'could not serialize' server.log)"
