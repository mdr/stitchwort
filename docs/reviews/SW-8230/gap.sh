#!/bin/sh
# gap.sw beside a rival that takes seat 9 and gives it back as fast as it
# can (SW-8230), on a throwaway server on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8230/gap.sh STITCHWORT STD WORK [PORT] [COUNT]
#
# It says how often each answer was given, and how many statements of the
# program's (not the rival's) PostgreSQL refused with a 40001.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55620}; count=${5:-3000}; web=0
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work"
. "$here/server.sh"
sql -d desk -c "alter system set log_line_prefix = '%u '" -c "select pg_reload_conf()" > /dev/null
sql -d desk -c "create role rival login" -c "create table seats (id bigint primary key)" \
  -c "create table notes (id bigint primary key)" -c "grant all on seats to rival"
printf '%s\n' "insert into seats values (9) on conflict do nothing;" "delete from seats where id = 9;" > "$work/rival.sql"
for how in alone inside; do
  echo "== $count inserts, $how"
  sql -d desk -c "delete from notes"
  pgbench -h 127.0.0.1 -p "$port" -U rival -n -c 1 -T 600 -f "$work/rival.sql" desk > /dev/null 2>&1 &
  rival=$!
  before=$(grep -c '^desk ERROR:  could not serialize' "$work/server.log")
  "$stitchwort" run --std-dir "$std" "$here/gap.sw" -- "$port" "$count" "$how" 2>&1
  kill $rival; wait $rival 2> /dev/null
  echo "  40001s: $(($(grep -c '^desk ERROR:  could not serialize' "$work/server.log") - before))"
done
pg_ctl stop -m fast -D "$work/data" > /dev/null
