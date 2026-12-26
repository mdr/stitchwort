#!/bin/sh
# `task test:postgres`: does each statement of Std.Sql mean on a real
# PostgreSQL what it means on the model (SW-7995)? Starts a throwaway
# server on 127.0.0.1, runs agreement.sw against a database in the C
# locale and one in an ICU locale, and stops the server it started, however
# it ends. PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/postgres-conformance/agree.sh STITCHWORT [SEED] [COUNT] [PORT]
#
# STITCHWORT is the compiler's binary; SEED (default 1) chooses the
# generated models and statements, and COUNT (default 40) how many queries
# each of the three models gets, with as many writes: every kind is made once
# for each model even where COUNT is less than there are kinds, but with a
# COUNT much below 40 some generated writes are never saved, and the run
# fails. To run it
# with a standard library other than the one STITCHWORT finds by itself,
# such as a worktree's, export STITCHWORT_STD_DIR=…/crates/elab/src/std:
# the binary may be another checkout's. The exit
# status is 0 when nothing differed and every kind of operation was
# compared; a failure says the seed to run again.
set -u
stitchwort=$1
seed=${2:-1}
count=${3:-40}
port=${4:-55495}
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/sw-postgres.XXXXXX") || exit 1
data=$work/data
started=no

finish() {
  if [ "$started" = yes ]; then pg_ctl stop -m immediate -D "$data" > /dev/null 2>&1; fi
  rm -rf "$work"
}
trap finish EXIT
trap 'exit 130' INT TERM

initdb -D "$data" -A trust -U desk -E UTF8 --locale=C > "$work/initdb.log" 2>&1 || { cat "$work/initdb.log"; exit 1; }
pg_ctl start -w -D "$data" -l "$work/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories= -c fsync=off" > /dev/null \
  || { cat "$work/server.log"; exit 1; }
started=yes
createdb -h 127.0.0.1 -p "$port" -U desk agree_c || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk --template=template0 --locale-provider=icu --icu-locale=en-US agree_icu || exit 1

status=0
for database in agree_c agree_icu; do
  (cd "$work" && "$stitchwort" run "$here/agreement.sw" -- "$port" "$database" "$seed" "$count") || status=1
done
if [ "$status" != 0 ]; then
  echo "test:postgres failed: run it again with SEED=$seed COUNT=$count"
fi
exit $status
