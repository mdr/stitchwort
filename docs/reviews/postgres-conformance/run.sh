#!/bin/sh
# Runs the Std.Postgres conformance programs against a throwaway
# PostgreSQL on 127.0.0.1 (SW-7979). PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/postgres-conformance/run.sh STITCHWORT DATA [PORT]
#
# STITCHWORT is the compiler's binary, DATA a folder that doesn't exist yet
# (the server's files; delete it afterwards), PORT defaults to 55479. The
# server is stopped by its own pg_ctl. What it prints is output.txt; the
# last part is examples/accept/sql-service.sw, the same service through
# Sql.overPostgres (SW-7999).
set -u
stitchwort=$1
data=$2
port=${3:-55479}
here=$(cd "$(dirname "$0")" && pwd)

initdb -D "$data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
start() {
  pg_ctl start -w -D "$data" -l "$data/server.log" \
    -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null
}
start || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk desk

"$stitchwort" run "$here/conformance.sw" -- "$port" main

"$stitchwort" run "$here/conformance.sw" -- "$port" stopped &
program=$!
sleep 4
pg_ctl stop -m immediate -D "$data" > /dev/null
wait "$program"

start || exit 1
echo
"$stitchwort" run "$here/parcels.sw" -- "$port"
echo
"$stitchwort" run "$here/../../../examples/accept/sql-service.sw" -- "$port"
pg_ctl stop -m fast -D "$data" > /dev/null
