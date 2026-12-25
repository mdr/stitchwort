#!/bin/sh
# SW-8277: what stands beside a service's table when the database is not
# ahead of it: STITCHWORT STD WORK [PORT], all paths absolute. See README.md.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55640}; web=$((port + 1))
here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$work"; mkdir -p "$work"; cp -r "$here/../SW-8230/desk" "$work/desk"; rm -rf "$work/desk/.stitchwort"
. "$here/../SW-8230/server.sh"
sql -c 'select version()'
migrate schema 127.0.0.1 $port desk "$work/desk/migrations" "$work/desk/src/Desk/Schema.sw" Desk

# requests DATABASE [ACCEPTED ...]: the service on it, a fixed list of requests, and what is left.
requests() {
  db=$1
  serve "$@" || return
  : > "$work/err"; : > "$work/out"
  ask GET bookings
  ask POST bookings '{"id":3,"starts":50,"ends":60}'
  ask POST bookings '{"id":4,"starts":1,"ends":99999999}'
  ask POST bookings '{"id":9,"starts":1,"ends":2}'
  ask GET bookings
  ask DELETE bookings/1
  ask DELETE bookings/9
  ask GET bookings
  cat "$work/err" "$work/out" | grep '^500' | sort -u | sed 's/^/  log: /'
  sql -d "$db" -c "select 'notes: ' || string_agg(n::text, ' ') from notes n" 2> /dev/null
  unserve
}
# by_hand NAME SQL AFTER-SQL [ACCEPTED ...]: made in the database by hand, no migration; then the service starts.
by_hand() {
  db="d_$1"; echo; echo "== $1: $2"; echo "   then: $3"; shape=$2; rows=$3; shift 3
  createdb -h 127.0.0.1 -p $port -U desk "$db"
  migrate apply 127.0.0.1 $port desk "$db" "$work/desk/migrations" > /dev/null
  sql -d "$db" -c "$shape" 2>&1; sql -d "$db" -c "$rows" 2>&1
  requests "$db"
  [ $# = 0 ] || { echo "-- the same, accepted: $*"; requests "$db" "$@"; }
}
two="insert into bookings values (1, 10, 20), (2, 30, 40)"
notes="insert into notes values (1, 1), (2, 2)"
by_hand reference "create table notes (id bigint primary key, booking bigint references bookings (id))" "$two; $notes"
by_hand cascade "create table notes (id bigint primary key, booking bigint references bookings (id) on delete cascade)" "$two; $notes"
by_hand set_null "create table notes (id bigint primary key, booking bigint references bookings (id) on delete set null)" "$two; $notes"
by_hand other_schema "create schema audit; create table audit.notes (id bigint primary key, booking bigint references bookings (id))" "$two; insert into audit.notes values (1, 1)"
by_hand child "create table bookings_old () inherits (bookings)" "$two; insert into bookings_old values (9, 90, 100), (1, 11, 21)" "bookings_old inherits from bookings"
by_hand child_empty "create table bookings_old () inherits (bookings)" "$two"
by_hand child_parted "create table bookings_old () inherits (bookings)" "$two; insert into bookings_old values (9, 90, 100); alter table bookings_old no inherit bookings"
by_hand partitioned "drop table bookings; create table bookings (id bigint primary key, starts bigint not null, ends bigint not null) partition by range (id); create table bookings_low partition of bookings for values from (0) to (5); create table bookings_high partition of bookings for values from (5) to (100)" "$two; insert into bookings values (9, 90, 100)" "bookings is in the database, but not as a plain table"
by_hand generated_stored "alter table bookings add seconds integer generated always as ((ends - starts) * 60) stored" "$two"
by_hand generated_virtual "alter table bookings add seconds integer generated always as ((ends - starts) * 60) virtual" "$two"
by_hand generated_virtual_not_null "alter table bookings add seconds integer generated always as (nullif((ends - starts) * 60, 600)) virtual not null" "insert into bookings values (1, 10, 21), (2, 30, 41)"
by_hand domain_plain "create domain short as text check (length(value) < 5); alter table bookings add label short" "$two"
by_hand domain_no_null "create domain given as text check (value is not null); alter table bookings add label given" "insert into bookings values (1, 10, 20, 'a'), (2, 30, 40, 'b')"
by_hand domain_not_null "create domain needed as text not null; alter table bookings add label needed" "insert into bookings values (1, 10, 20, 'a')"
by_hand domain_default "create domain filled as text default 'toolong' check (length(value) < 5); alter table bookings add label filled default null" "$two; alter table bookings alter label drop default"
by_hand domain_known "create domain hour as bigint check (value < 48); alter table bookings alter ends type hour" "$two"
by_hand trigger_and_rule "create function shout() returns trigger language plpgsql as 'begin return new; end'; create trigger shout before insert on bookings for each row execute function shout(); create rule quiet as on delete to bookings do instead nothing" "$two" "bookings: the trigger shout"

echo; echo "== the same as migrations of the program's own"
# own NAME SQL AFTER-SQL [ACCEPTED ...]: 0002 in the program's folder, the schema file made from it, both run.
own() {
  db="o_$1"; echo; echo "-- $1: $2"; shape=$2; rows=$3; shift 3
  rm -rf "$work/desk"; cp -r "$here/../SW-8230/desk" "$work/desk"; rm -rf "$work/desk/.stitchwort"
  echo "$shape;" > "$work/desk/migrations/0002_more.sql"
  migrate schema 127.0.0.1 $port desk "$work/desk/migrations" "$work/desk/src/Desk/Schema.sw" Desk
  createdb -h 127.0.0.1 -p $port -U desk "$db"
  migrate apply 127.0.0.1 $port desk "$db" "$work/desk/migrations"
  sql -d "$db" -c "$rows" 2>&1
  requests "$db"
  [ $# = 0 ] || { echo "-- the same, accepted: $*"; requests "$db" "$@"; }
}
own child "create table bookings_old () inherits (bookings)" "$two; insert into bookings_old values (9, 90, 100)" "bookings_old inherits from bookings"
own generated "alter table bookings add seconds integer generated always as ((ends - starts) * 60) stored" "$two"
own domain "create domain given as text check (value is not null); alter table bookings add label given" "insert into bookings values (1, 10, 20, 'a')"

echo; echo "== a program of before 0002, beside a database that has it (o_child)"
rm "$work/desk/migrations/0002_more.sql"
migrate schema 127.0.0.1 $port desk "$work/desk/migrations" "$work/desk/src/Desk/Schema.sw" Desk
requests o_child
echo "-- the same, accepted: bookings_old inherits from bookings"
requests o_child "bookings_old inherits from bookings"

echo; echo "== cost"
"$stitchwort" run --std-dir "$std" "$here/queries.sw" -- nine > "$work/nine.sql"
"$stitchwort" run --std-dir "$std" "$here/queries.sw" -- one > "$work/one.sql"
cat "$work/nine.sql" "$work/one.sql" > "$work/ten.sql"
cost() { for f in nine one ten nine one ten; do echo "$1 $f: $(pgbench -h 127.0.0.1 -p $port -U desk -n -T 5 -f "$work/$f.sql" "$2" 2> /dev/null | grep 'latency average')"; done; }
createdb -h 127.0.0.1 -p $port -U desk big
i=0; while [ $i -lt 300 ]; do echo "create table t$i (id bigint primary key, a text, b bigint, c text, up bigint references t0 (id));"; i=$((i+1)); done > "$work/big.sql"
sql -d big -f "$work/big.sql"; sql -d big -c analyze; sql -d d_reference -c analyze
cost small d_reference; cost 300-tables big
pg_ctl stop -m fast -D "$work/data" > /dev/null
echo "all done"
