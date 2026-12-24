#!/bin/sh
# What a service does beside PostgreSQL's own constraints (SW-8230), on a
# throwaway server on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8230/constraints.sh STITCHWORT STD WORK [PORT]
#
# STD is the standard library's folder, WORK a folder that doesn't exist
# yet. PORT (55600) is the database's, and the next one the service's.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55600}; web=$((port + 1))
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work" && cp -r "$here/desk" "$work/desk"
. "$here/server.sh"
schema() { migrate schema 127.0.0.1 "$port" desk "$work/desk/migrations" "$work/desk/src/Desk/Schema.sw" Desk; }
echo "== beside a check constraint, which the schema file names"
schema
migrate apply 127.0.0.1 "$port" desk desk "$work/desk/migrations"
if serve; then
  echo "a booking; one that ends before it starts; two in one transaction, the second broken:"
  ask POST bookings '{"id":1,"starts":10,"ends":20}'
  ask POST bookings '{"id":2,"starts":9,"ends":4}'
  ask POST both '{"first":{"id":3,"starts":30,"ends":40},"second":{"id":4,"starts":9,"ends":4}}'
  ask GET bookings
  echo "the service's log of the failures:"; sed -n '/500/s/^/  /p' "$work/err" "$work/out"
  unserve
fi
echo "== the same, with a check added by hand that the schema file doesn't name"
sql -d desk -c "alter table bookings add constraint short check (ends - starts < 100)"
serve && unserve
sql -d desk -c "alter table bookings drop constraint short"
echo "== a migration adds an exclusion constraint"
cp "$here/changes/15_exclude.sql" "$work/desk/migrations/0002_exclude.sql"
schema
migrate apply 127.0.0.1 "$port" desk desk "$work/desk/migrations"
serve && unserve
pg_ctl stop -m fast -D "$work/data" > /dev/null
