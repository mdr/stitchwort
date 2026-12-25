#!/bin/sh
# SW-8369: a `not null` that is not valid for old rows, a key over a generated
# column, and a reference to a partition that is itself split:
# STITCHWORT STD WORK [PORT], all paths absolute. See README.md.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55660}; web=$((port + 1))
here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$work"; mkdir -p "$work"; cp -r "$here/../SW-8230/desk" "$work/desk"; rm -rf "$work/desk/.stitchwort"
. "$here/../SW-8230/server.sh"
sql -c 'select version()'
start() {
  key=$1; shift
  echo "-- the start, the key of bookings in the schema: $key${1:+, accepting: $1}"
  "$stitchwort" run --std-dir "$std" "$here/start.sw" -- "$port" "$db" "$key" "$@" 2>&1 | grep -v 'was not checked\|were not compared\|^note: checking the parts' | sed 's/^/  /'
}
# begin NAME SQL: a database made by the SQL, and what the schema command says of it.
begin() {
  db="k_$1"; echo; echo "== $1: $2"
  rm -f "$work"/desk/migrations/*; echo "$2;" > "$work/desk/migrations/0001_all.sql"
  migrate schema 127.0.0.1 "$port" desk "$work/desk/migrations" "$work/Schema.sw"
  grep 'column\|name = \|key = \|unique = ' "$work/Schema.sw"
  createdb -h 127.0.0.1 -p "$port" -U desk "$db"; sql -d "$db" -c "$2"
}
after() { echo "-- $1"; sql -d "$db" -c "$1" 2>&1 | sed 's/^/  /'; }
rooms="create table rooms (id bigint primary key)"

begin old_nulls "$rooms; create table bookings (id bigint primary key, room bigint)"
after "insert into bookings values (1, null)"
after "alter table bookings add constraint room_given not null room not valid"
after "select attnotnull from pg_attribute where attrelid = 'bookings'::regclass and attname = 'room'"
after "select contype, conkey, conparentid, pg_get_constraintdef(oid) from pg_constraint where conrelid = 'bookings'::regclass"
start id
after "insert into bookings values (2, null)"
after "alter table bookings validate constraint room_given"
after "update bookings set room = 7"
after "alter table bookings validate constraint room_given"
start id
begin old_nulls_file "$rooms; create table bookings (id bigint primary key, room bigint, size numeric, twice bigint generated always as (room * 2) stored); alter table bookings add constraint room_given not null room not valid; alter table bookings add constraint size_given not null size not valid; alter table bookings add constraint twice_given not null twice not valid"
begin old_nulls_split "$rooms; create table bookings (id bigint primary key, room bigint) partition by range (id); create table bookings_low partition of bookings for values from (0) to (5); create table bookings_rest partition of bookings default; alter table bookings add constraint room_given not null room not valid"
after "select conrelid::regclass, conname, conparentid, coninhcount, pg_get_constraintdef(oid) from pg_constraint where contype = 'n' and conrelid::regclass::text like 'bookings%' order by 1, 2"
start id
after "create table bookings_new (id bigint primary key, room bigint)"
after "alter table bookings validate constraint room_given"
after "alter table bookings_new add constraint new_given not null room not valid"
after "alter table bookings detach partition bookings_rest"
after "alter table bookings attach partition bookings_new default"
start id

begin generated_key "$rooms; create table bookings (id bigint not null, room bigint not null, twice bigint generated always as (id * 2) stored primary key)"
start id
start twice
start none
begin generated_in_key "$rooms; create table bookings (id bigint, room bigint not null, twice bigint generated always as (room * 2) stored, primary key (id, twice))"
start id
begin generated_virtual_key "$rooms; create table bookings (id bigint, room bigint not null, twice bigint generated always as (room * 2) virtual, primary key (id, twice))"

begin split_part "create table rooms (id bigint primary key) partition by range (id); create table rooms_low partition of rooms for values from (0) to (10) partition by range (id); create table rooms_a partition of rooms_low for values from (0) to (5); create table rooms_b partition of rooms_low for values from (5) to (10); create table rooms_rest partition of rooms default; create table bookings (id bigint primary key, room bigint not null); create table signs (id bigint primary key, room bigint references rooms_low (id))"
start id
after "insert into rooms values (1), (2)"
after "insert into signs values (1, 1)"
after "update rooms set id = 6 where id = 2"
after "update rooms set id = 20 where id = 2"
after "update rooms set id = 20 where id = 1"
after "delete from rooms where id = 2"
pg_ctl stop -m fast -D "$work/data" > /dev/null
echo "all done"
