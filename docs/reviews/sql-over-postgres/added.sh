#!/bin/sh
# Adds with a key the database makes, through Sql.overPostgres (SW-8010):
# added.sw on a throwaway PostgreSQL. PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/sql-over-postgres/added.sh STITCHWORT DATA [PORT]
#
# STITCHWORT is the compiler's binary, DATA a folder that doesn't exist yet
# (the server's files; delete it afterwards). The server is stopped by
# this script. What it prints is added-output.txt.
set -u
stitchwort=$1
data=$2
port=${3:-55486}
here=$(cd "$(dirname "$0")" && pwd)

initdb -D "$data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$data" -l "$data/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk desk
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select version()"
psql -h 127.0.0.1 -p "$port" -U desk -d desk -q -c "create table parcels (id bigint generated always as identity primary key, tracking text not null unique); create table labels (code text primary key, parcel bigint not null)"
"$stitchwort" run "$here/added.sw" -- "$port"
echo "the tables as psql reads them (id|tracking, then code|parcel):"
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select id, tracking from parcels order by id" | sed 's/^/  /'
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select code, parcel from labels order by code" | sed 's/^/  /'
pg_ctl stop -m fast -D "$data" > /dev/null
