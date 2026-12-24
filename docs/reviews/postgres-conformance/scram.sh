#!/bin/sh
# Signs in to a throwaway PostgreSQL on 127.0.0.1 with a password, by
# SCRAM-SHA-256 (SW-8000). PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/postgres-conformance/scram.sh STITCHWORT DATA [PORT]
#
# STITCHWORT is the compiler's binary, DATA a folder that doesn't exist yet
# (the server's files; delete it afterwards), PORT defaults to 55480. The
# server lets nobody in without the password (`initdb -A scram-sha-256`,
# with `password_encryption` at its default, scram-sha-256, and
# `scram_iterations` at its default, 4096), and is stopped by its own
# pg_ctl. What it prints on standard output is scram-output.txt; the
# timings go to standard error.
set -u
stitchwort=$1
data=$2
port=${3:-55480}
here=$(cd "$(dirname "$0")" && pwd)
PGPASSWORD_DESK='correct horse battery staple'
export PGPASSWORD_DESK

pwfile=$(mktemp)
printf '%s\n' "$PGPASSWORD_DESK" > "$pwfile"
initdb -D "$data" -A scram-sha-256 --pwfile="$pwfile" -U desk -E UTF8 --locale=C > /dev/null || exit 1
rm -f "$pwfile"
pg_ctl start -w -D "$data" -l "$data/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
PGPASSWORD=$PGPASSWORD_DESK createdb -h 127.0.0.1 -p "$port" -U desk desk

"$stitchwort" run "$here/scram.sw" -- "$port"
pg_ctl stop -m fast -D "$data" > /dev/null
