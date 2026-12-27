#!/bin/sh
# Four sessions race for the same few keys through Sql.overPostgres
# (SW-8393): race.sw, about 20 s, on the server that dev/with-postgres makes
# for it:
#
#   dev/with-postgres -- sh docs/reviews/sql-over-postgres/race.sh STITCHWORT [SEED] [ROUNDS]
#
# STITCHWORT is the compiler's binary (export STITCHWORT_STD_DIR to run it
# with another library than its own). When something is wrong a copy of the
# server's log is kept, and the last line says where. The exit status is 0
# when every round's answers and rows are those of some order of its
# transactions on the model, none is a failure, and PostgreSQL did refuse
# transactions in both ways a race can end, and saved each kind of
# operation: a run without those has tested nothing.
set -u
: "${WITH_POSTGRES_LOG:?run this under dev/with-postgres, on a server of its own}"
stitchwort=$1
seed=${2:-1}
rounds=${3:-300}
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sw-race.XXXXXX") || exit 1

finish() {
  status=$?
  if [ "$status" = 0 ]; then rm -rf "$work"; return; fi
  rm -f "$work/race"
  cp "$WITH_POSTGRES_LOG" "$work/server.log" && echo "SEED=$seed ROUNDS=$rounds; the server's log is $work/server.log"
}
trap finish EXIT
trap 'exit 130' INT TERM

"$stitchwort" build "$here/race.sw" -o "$work/race" > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
createuser --superuser desk && createdb -O desk desk || exit 1 # race.sw's own user and database
export PGUSER=desk PGDATABASE=desk
# Each line of the log begins with its error's code, for `refusals` below.
psql -X -q -c "alter system set log_line_prefix = '%e '" -c "select pg_reload_conf()" > /dev/null || exit 1
psql -X -q << 'SQL'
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

"$work/race" seed "$PGPORT" "$seed" "$rounds" || exit 1
psql -X -q -c "analyze"
pids=""
for session in 0 1 2 3; do
  "$work/race" work "$PGPORT" "$seed" "$rounds" "$session" &
  pids="$pids $!"
done
status=0
for pid in $pids; do wait "$pid" || status=1; done
if [ $status != 0 ]; then echo "a session stopped early"; exit 1; fi
"$work/race" judge "$PGPORT" "$seed" "$rounds" || status=1

refusals() { grep -c "^$1 ERROR:" "$WITH_POSTGRES_LOG"; }
conflicts=$(refusals 40001)
unseen=$(refusals 23505)
echo "refused by PostgreSQL: $conflicts times as a conflict (40001), $unseen times for a row not seen (23505)"
if [ "$conflicts" = 0 ] || [ "$unseen" = 0 ]; then
  echo "one of the two never happened, so this run doesn't test it"
  status=1
fi
exit $status
