#!/bin/sh
# The old copy of a service beside a database that a migration has moved
# ahead of it (SW-8232), on a throwaway server on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8230/ahead.sh STITCHWORT STD WORK [PORT] [CHANGE...]
#
# For each file of changes/ (or those named): the old copy runs, the file
# is applied as migration 2, the old copy's connection is ended, and it is
# asked for each kind of statement; then another old copy is started.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55630}; web=$((port + 1))
shift 3; [ $# -gt 0 ] && shift
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work" && cp -r "$here/desk" "$work/desk"
. "$here/server.sh"
migrate schema 127.0.0.1 "$port" desk "$work/desk/migrations" "$work/desk/src/Desk/Schema.sw" Desk
[ $# -gt 0 ] || set -- $(cd "$here/changes" && ls | sed 's/\.sql$//')
for change; do
  db="d_$change"
  createdb -h 127.0.0.1 -p "$port" -U desk "$db"
  migrate apply 127.0.0.1 "$port" desk "$db" "$work/desk/migrations" > /dev/null
  sql -d "$db" -c "insert into bookings values (1, 10, 20), (2, 30, 40)"
  echo; echo "== $change: $(cat "$here/changes/$change.sql")"
  serve "$db" > "$work/start" || { cat "$work/start"; continue; }
  rm -rf "$work/next"; cp -r "$work/desk/migrations" "$work/next"
  cp "$here/changes/$change.sql" "$work/next/0002_$change.sql"
  migrate apply 127.0.0.1 "$port" desk "$db" "$work/next" | grep -v 'run and recorded'
  sql -d desk -c "select pg_terminate_backend(pid) from pg_stat_activity where datname = '$db'" > /dev/null
  : > "$work/err"; : > "$work/out"
  ask GET bookings
  ask POST bookings '{"id":3,"starts":50,"ends":60}'
  ask PUT bookings '{"id":2,"starts":31,"ends":41}'
  ask DELETE bookings/1
  case $change in *pointing_here*)
    echo "bookings and notes afterwards: $(sql -d "$db" -c "select (select string_agg(id::text, ', ' order by id) from bookings) || '; ' || coalesce((select string_agg(n::text, ' ' order by id) from notes n), 'none')")" ;;
  esac
  echo "said by the old copy as it connected again:"
  cat "$work/err" "$work/out" | grep -v '^.*200 \|409 ' | sort -u | sed 's/^/  /'
  unserve
  echo "another old copy started now:"
  serve "$db" && unserve
done 2>&1
pg_ctl stop -m fast -D "$work/data" > /dev/null
