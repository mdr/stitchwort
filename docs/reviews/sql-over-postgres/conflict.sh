#!/bin/sh
# A real serialization failure through Sql.overPostgres (SW-8020, item 5):
# conflict.sw on a throwaway PostgreSQL. PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/sql-over-postgres/conflict.sh STITCHWORT DATA [PORT]
#
# STITCHWORT is the compiler's binary, DATA a folder that doesn't exist yet
# (the server's files; delete it afterwards). The server is stopped by
# this script. What it prints is conflict-output.txt.
set -u
stitchwort=$1
data=$2
port=${3:-55485}
here=$(cd "$(dirname "$0")" && pwd)

initdb -D "$data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$data" -l "$data/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk desk
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select version()"
psql -h 127.0.0.1 -p "$port" -U desk -d desk -q -c "create table seats (who text)"
"$stitchwort" run "$here/conflict.sw" -- "$port"
echo "the server's log of it:"
grep -c "could not serialize access" "$data/server.log" | sed 's/^/  lines saying "could not serialize access": /'
pg_ctl stop -m fast -D "$data" > /dev/null
