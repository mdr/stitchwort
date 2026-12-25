#!/bin/sh
# SW-8357: checks and foreign keys that don't hold every row, and references
# to one partition: STITCHWORT STD WORK [PORT], all paths absolute. See README.md.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55640}; web=$((port + 1))
here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$work"; mkdir -p "$work"; cp -r "$here/../SW-8230/desk" "$work/desk"; rm -rf "$work/desk/.stitchwort"
. "$here/../SW-8230/server.sh"
sql -c 'select version()'
start() {
  linked=$1; shift
  echo "-- the start, $linked the reference in the schema${1:+, accepting: $1}"
  "$stitchwort" run --std-dir "$std" "$here/start.sw" -- "$port" "$db" "$linked" "$@" 2>&1 | grep -v 'was not checked\|were not compared\|^note: checking the parts' | sed 's/^/  /'
}
# begin NAME SQL: a database made by the SQL, and what the schema command says of it.
begin() {
  db="k_$1"; echo; echo "== $1: $2"
  rm -f "$work"/desk/migrations/*; echo "$2;" > "$work/desk/migrations/0001_all.sql"
  migrate schema 127.0.0.1 "$port" desk "$work/desk/migrations" "$work/Schema.sw"
  grep 'references = \[{\|checks = \|column = ' "$work/Schema.sw"
  createdb -h 127.0.0.1 -p "$port" -U desk "$db"; sql -d "$db" -c "$2"
}
after() { echo "-- $1"; sql -d "$db" -c "$1" 2>&1 | sed 's/^/  /'; }
rooms="create table rooms (id bigint primary key)"
bookings="create table bookings (id bigint primary key, room bigint not null"

begin not_enforced "$rooms; $bookings constraint to_room references rooms (id) on delete cascade not enforced)"
after "insert into bookings values (1, 99)"
start with; start without
start with "bookings: the schema's reference room to rooms.id is not enforced by the database (to_room)"
after "alter table bookings alter constraint to_room enforced"
after "delete from bookings"
after "alter table bookings alter constraint to_room enforced"
start with

begin not_valid "$rooms; $bookings)"
after "insert into bookings values (1, 99)"
after "alter table bookings add constraint to_room foreign key (room) references rooms (id) not valid"
start with; start without
after "insert into bookings values (2, 98)"
after "alter table bookings validate constraint to_room"
after "delete from bookings"
after "alter table bookings validate constraint to_room"
start with
begin not_valid_file "$rooms; $bookings); alter table bookings add constraint to_room foreign key (room) references rooms (id) not valid"

begin checks "$rooms; $bookings references rooms (id), constraint low check (room < 50) not enforced); alter table bookings add constraint high check (room > 0) not valid"
start with

begin one_partition "create table rooms (id bigint primary key) partition by range (id); create table rooms_low partition of rooms for values from (0) to (5); create table rooms_rest partition of rooms default; $bookings references rooms (id)); create table keys (id bigint primary key, room bigint references rooms_low (id)); create table locks (id bigint primary key, room bigint references rooms (id)); create table signs (id bigint primary key, room bigint references rooms_low (id) not enforced)"
start with

begin generated "$rooms; $bookings references rooms (id), twice bigint generated always as (room * 2) stored unique references rooms (id))"
start with
pg_ctl stop -m fast -D "$work/data" > /dev/null
echo "all done"
