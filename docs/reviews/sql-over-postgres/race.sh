#!/bin/sh
# Four sessions race for the same few keys through Sql.overPostgres
# (SW-8393): race.sw on a throwaway PostgreSQL, about 20 s. PostgreSQL's
# tools must be on PATH:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/sql-over-postgres/race.sh STITCHWORT [SEED] [ROUNDS] [PORT]
#
# STITCHWORT is the compiler's binary (export STITCHWORT_STD_DIR to run it
# with another library than its own). The server is stopped by this script,
# and its files are deleted unless something is wrong: then the server's log
# is kept, and the last line says where. The exit status is 0 when every round's
# answers and rows are those of some order of its transactions on the
# model, none is a failure, and PostgreSQL did refuse transactions in both
# ways a race can end, and saved each kind of operation: a run without
# those has tested nothing.
set -u
stitchwort=$1
seed=${2:-1}
rounds=${3:-300}
port=${4:-55488}
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sw-race.XXXXXX") || exit 1
started=no

finish() {
  status=$?
  if [ "$started" = yes ]; then pg_ctl stop -m immediate -D "$work/data" > /dev/null 2>&1; fi
  rm -rf "$work/data" "$work/race"
  if [ "$status" = 0 ]; then rm -rf "$work"; else echo "SEED=$seed ROUNDS=$rounds; the server's log is $work/server.log"; fi
}
trap finish EXIT
trap 'exit 130' INT TERM

"$stitchwort" build "$here/race.sw" -o "$work/race" > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
initdb -D "$work/data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$work/data" -l "$work/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories= -c fsync=off -c log_line_prefix='%e '" > /dev/null || exit 1
started=yes
createdb -h 127.0.0.1 -p "$port" -U desk desk
psql -h 127.0.0.1 -p "$port" -U desk -d desk -X -q << 'SQL'
create table places (id bigint primary key, hall bigint not null, seat bigint not null, code bigint unique, unique (hall, seat));
create table notes (id bigint generated always as identity (start 1000000000) primary key, label bigint not null unique,
  shelf bigint not null, spot bigint not null, unique (shelf, spot));
create table counters (id bigint primary key, held bigint not null);
create schema race;
create table race.answers (round bigint, session bigint, place bigint, line text);
create index on race.answers (round);
-- Returns when all four sessions have come to the round. It doesn't sleep between looks, so that they go on together.
create function race.meet(at bigint) returns void language plpgsql as $$
declare since timestamptz := clock_timestamp();
begin
  while (select count(distinct session) from race.answers where round = at) < 4 loop
    if clock_timestamp() > since + interval '10 s' then raise exception 'a session did not come to round %', at; end if;
  end loop;
end $$;
SQL

"$work/race" seed "$port" "$seed" "$rounds" || exit 1
psql -h 127.0.0.1 -p "$port" -U desk -d desk -X -q -c "analyze"
pids=""
for session in 0 1 2 3; do
  "$work/race" work "$port" "$seed" "$rounds" "$session" &
  pids="$pids $!"
done
status=0
for pid in $pids; do wait "$pid" || status=1; done
if [ $status != 0 ]; then echo "a session stopped early"; exit 1; fi
"$work/race" judge "$port" "$seed" "$rounds" || status=1

refusals() { grep -c "^$1 ERROR:" "$work/server.log"; }
conflicts=$(refusals 40001)
unseen=$(refusals 23505)
echo "refused by PostgreSQL: $conflicts times as a conflict (40001), $unseen times for a row not seen (23505)"
if [ "$conflicts" = 0 ] || [ "$unseen" = 0 ]; then
  echo "one of the two never happened, so this run doesn't test it"
  status=1
fi
exit $status
