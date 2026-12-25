#!/bin/sh
# SW-8343: what the schema command says it can't write down, and whether a
# service starts once its advice is followed: STITCHWORT STD WORK [PORT],
# all paths absolute. See README.md.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55640}; web=$((port + 1))
here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$work"; mkdir -p "$work"; cp -r "$here/../SW-8230/desk" "$work/desk"; rm -rf "$work/desk/.stitchwort"
. "$here/../SW-8230/server.sh"
sql -c 'select version()'
# step SQL: the program's next migration, the schema file made again, the migrations run, and the service started.
step() {
  number=$((number + 1)); echo; echo "-- migration $number: $1"
  echo "$1;" > "$work/desk/migrations/000${number}_step.sql"
  migrate schema 127.0.0.1 $port desk "$work/desk/migrations" "$work/desk/src/Desk/Schema.sw" Desk
  migrate apply 127.0.0.1 $port desk "$db" "$work/desk/migrations"
  serve "$db" || return
  : > "$work/err"; : > "$work/out"
  ask POST bookings "{\"id\":$number,\"starts\":50,\"ends\":60}"; ask GET bookings
  unserve
}
# begin NAME: a new database for the desk's first migration alone.
begin() {
  number=1; db="w_$1"; echo; echo "== $1"
  rm -f "$work"/desk/migrations/000[2-9]_*; createdb -h 127.0.0.1 -p $port -U desk "$db"
}
begin stored
step "alter table bookings add seconds bigint generated always as ((ends - starts) * 60) stored"
echo; echo "the head of the schema file:"; grep '^--' "$work/desk/src/Desk/Schema.sw" | sed 's/^/  /'
begin virtual
step "alter table bookings add seconds bigint generated always as ((ends - starts) * 60) virtual"
begin unique
step "alter table bookings add seconds bigint generated always as ((ends - starts) * 60) stored, add unique (seconds)"
step "alter table bookings drop constraint bookings_seconds_key"
begin child
step "create table bookings_old () inherits (bookings)"
step "alter table bookings_old no inherit bookings"
pg_ctl stop -m fast -D "$work/data" > /dev/null
echo "all done"
