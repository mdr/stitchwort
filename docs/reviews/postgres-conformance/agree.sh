#!/bin/sh
# `task test:postgres`: does each statement of Std.Sql mean on a real
# PostgreSQL what it means on the model (SW-7995)? Runs agreement.sw
# against a database in the C locale and one in an ICU locale, on the
# server that dev/with-postgres makes for it:
#
#   dev/with-postgres -- sh docs/reviews/postgres-conformance/agree.sh STITCHWORT [SEED] [COUNT]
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
: "${WITH_POSTGRES_LOG:?run this under dev/with-postgres, on a server of its own}"
stitchwort=$1
seed=${2:-1}
count=${3:-40}
here=$(cd "$(dirname "$0")" && pwd)
# The program runs in a folder of its own, so that its check cache isn't left here.
work=$(mktemp -d "${TMPDIR:-/tmp}/sw-postgres.XXXXXX") || exit 1
trap 'rm -rf "$work"' EXIT
trap 'exit 130' INT TERM

createuser --superuser desk || exit 1 # agreement.sw signs in as desk
createdb -O desk agree_c || exit 1
createdb -O desk --template=template0 --locale-provider=icu --icu-locale=en-US agree_icu || exit 1

status=0
for database in agree_c agree_icu; do
  (cd "$work" && "$stitchwort" run "$here/agreement.sw" -- "$PGPORT" "$database" "$seed" "$count") || status=1
done
if [ "$status" != 0 ]; then
  echo "test:postgres failed: run it again with SEED=$seed COUNT=$count"
fi
exit $status
