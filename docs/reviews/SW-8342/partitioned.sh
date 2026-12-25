#!/bin/sh
# SW-8342: a service beside a partitioned `bookings`: STITCHWORT STD WORK
# [PORT], all paths absolute. See README.md.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55640}; web=$((port + 1))
here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$work"; mkdir -p "$work"; cp -r "$here/../SW-8230/desk" "$work/desk"; rm -rf "$work/desk/.stitchwort"
. "$here/../SW-8230/server.sh"
sql -c 'select version()'
# requests DATABASE [ACCEPTED ...]: the service on it, and a fixed list of requests.
requests() {
  serve "$@" || return
  : > "$work/err"; : > "$work/out"
  ask POST bookings '{"id":3,"starts":50,"ends":60}'
  ask POST bookings '{"id":3,"starts":51,"ends":61}'
  ask POST bookings '{"id":7,"starts":70,"ends":80}'
  ask POST bookings '{"id":200,"starts":1,"ends":2}'
  ask PUT bookings '{"id":7,"starts":71,"ends":81}'
  ask DELETE bookings/1
  ask GET bookings
  cat "$work/err" "$work/out" | grep '^500' | sort -u | sed 's/^/  log: /'
  unserve
}
# try NAME SQL [ACCEPTED ...]: a new database, the SQL, and the service on it.
try() {
  db="p_$1"; echo; echo "== $1: $2"; shape=$2; shift 2
  createdb -h 127.0.0.1 -p $port -U desk "$db"
  # The record says the migrations have run; the tables are made here.
  migrate apply 127.0.0.1 $port desk "$db" "$work/desk/migrations" > /dev/null
  sql -d "$db" -c "$shape" 2>&1
  sql -d "$db" -c "insert into bookings values (1, 10, 20), (2, 30, 40)" 2>&1
  [ "$db" != p_referred ] || sql -d "$db" -c "insert into notes values (1, 1)"
  requests "$db"
  [ $# = 0 ] || { echo "-- the same, accepted: $*"; requests "$db" "$@"; }
}
columns="starts bigint not null, ends bigint not null, check (starts < ends)"
split="drop table bookings; create table bookings (id bigint primary key, $columns) partition by range (id); create table bookings_low partition of bookings for values from (0) to (5); create table bookings_high partition of bookings for values from (5) to (100)"

echo; echo "== a migration that splits the table, and the schema file made from it"
migrate schema 127.0.0.1 $port desk "$work/desk/migrations" "$work/desk/src/Desk/Schema.sw" Desk > /dev/null
cp "$work/desk/src/Desk/Schema.sw" "$work/Schema.sw"
echo "$split;" > "$work/desk/migrations/0002_split.sql"
migrate schema 127.0.0.1 $port desk "$work/desk/migrations" "$work/desk/src/Desk/Schema.sw" Desk
grep -v '^  *{ number\|hash = ' "$work/desk/src/Desk/Schema.sw"
createdb -h 127.0.0.1 -p $port -U desk own; migrate apply 127.0.0.1 $port desk own "$work/desk/migrations"
sql -d own -c "insert into bookings values (1, 10, 20), (2, 30, 40)"
requests own
rm "$work/desk/migrations/0002_split.sql"; cp "$work/Schema.sw" "$work/desk/src/Desk/Schema.sw"

try split "$split" "bookings is in the database, but not as a plain table"
echo; echo "== an older program, beside the split made by a migration"; requests own
try default "$split; create table bookings_rest partition of bookings default"
try deep "drop table bookings; create table bookings (id bigint primary key, $columns) partition by range (id); create table bookings_all partition of bookings default partition by hash (id); create table bookings_0 partition of bookings_all for values with (modulus 2, remainder 0); create table bookings_1 partition of bookings_all for values with (modulus 2, remainder 1)"
try hash_gap "drop table bookings; create table bookings (id bigint primary key, $columns) partition by hash (id); create table bookings_1 partition of bookings for values with (modulus 4, remainder 1); create table bookings_02 partition of bookings for values with (modulus 2, remainder 0)"
try wide_key "drop table bookings; create table bookings (id bigint, starts bigint not null, ends bigint not null, check (starts < ends), primary key (id, starts)) partition by range (starts); create table bookings_all partition of bookings default"
try own_unique "$split; create unique index one_start on bookings_low (starts)"
try own_constraint "$split; alter table bookings_low add constraint one_end unique (ends)"
try own_trigger "$split; create function shout() returns trigger language plpgsql as 'begin return new; end'; create trigger shout before insert on bookings_high for each row execute function shout()"
try own_check "$split; alter table bookings_low add constraint short check (ends < 55)"
try own_null "$split; alter table bookings add label text; alter table bookings_low alter column label set not null"
try trigger_above "$split; create function shout() returns trigger language plpgsql as 'begin return new; end'; create trigger shout before insert on bookings for each row execute function shout()"
try referred "$split; create table notes (id bigint primary key, booking bigint references bookings (id)); create table marks (id bigint primary key, booking bigint references bookings_low (id))"
try view "alter table bookings rename to held; create view bookings as select * from held"

echo; echo "== a partition detached, then attached, while the service runs"
db=p_default; serve $db > /dev/null
ask GET bookings
sql -d $db -c "alter table bookings detach partition bookings_low"; ask GET bookings
sql -d $db -c "alter table bookings attach partition bookings_low for values from (0) to (5)"; ask GET bookings
unserve

echo; echo "== a program that names a partition, not the table; then both"
sql -d p_split -c "truncate bookings"
"$stitchwort" run --std-dir "$std" "$here/part.sw" -- $port p_split bookings_low 2>&1 | sed 's/^/  /'
"$stitchwort" run --std-dir "$std" "$here/part.sw" -- $port p_split bookings bookings_low 2>&1 | sed 's/^/  /'

echo; echo "== a row two connections move and count on"
createdb -h 127.0.0.1 -p $port -U desk moved
sql -d moved -c "create table seats (id bigint primary key, hits bigint not null) partition by range (id)" -c "create table seats_low partition of seats for values from (0) to (5)" -c "create table seats_high partition of seats for values from (5) to (10)" -c "insert into seats values (1, 0)" -c "create table rival (one integer)"
echo "begin isolation level serializable; update seats set id = 8 - id, hits = hits + 1; insert into rival values (1); commit;" > "$work/rival.sql"
turns=300
for round in 1 2 3; do
  echo "-- round $round"; sql -d moved -c "update seats set hits = 0" -c "truncate rival"
  before=$(grep -c 'ERROR:  could not serialize\|ERROR:  tuple to be locked' "$work/server.log")
  pgbench -h 127.0.0.1 -p $port -U desk -n -c 1 -T 300 --max-tries=0 -R 40 -f "$work/rival.sql" moved > "$work/rival.out" 2>&1 & rival=$!
  "$stitchwort" run --std-dir "$std" "$here/moved.sw" -- $port $turns 2>&1
  kill $rival; wait $rival 2> /dev/null
  echo "  the other connection's moves: $(sql -d moved -c 'select count(*) from rival'); the row's count: $(sql -d moved -c 'select hits from seats')"
  echo "  refused as conflicts: $(($(grep -c 'ERROR:  could not serialize\|ERROR:  tuple to be locked' "$work/server.log") - before))"
done
echo "  every kind of error the server gave: "; grep 'ERROR:' "$work/server.log" | sed 's/.*ERROR:  //; s/"[^"]*"/…/g' | sort | uniq -c
pg_ctl stop -m fast -D "$work/data" > /dev/null
echo "all done"
