#!/bin/sh
# The lines `schema` suggests for the checks of trips/0001_trips.sql, and a
# program with those lines pasted under its table (declared.sw.txt), which
# checks. PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/SW-8441/suggest.sh STITCHWORT WORK [PORT]
#
# WORK is a folder that doesn't exist yet (delete it afterwards). The server
# is stopped by this script. What it prints is suggest-output.txt.
set -u
stitchwort=$1
work=$2
port=${3:-55995}
here=$(cd "$(dirname "$0")" && pwd)

mkdir -p "$work"
initdb -D "$work/data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$work/data" -l "$work/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
"$stitchwort" run "$here/schema.sw" -- schema 127.0.0.1 "$port" desk "$here/trips" "$work/Schema.sw"
pg_ctl stop -m fast -D "$work/data" > /dev/null
echo "== the schema file"
cat "$work/Schema.sw"
echo "== the schema file and the table with the lines, checked"
cp "$here/declared.sw.txt" "$work/declared.sw"
sed -n 's/^--   trips: /    /p' "$work/Schema.sw" >> "$work/declared.sw"
cd "$work" || exit 1
for file in Schema.sw declared.sw; do
  "$stitchwort" check "$file" 2>&1 | grep -v '^note: checking' && continue
  echo "$file: nothing to say"
done
