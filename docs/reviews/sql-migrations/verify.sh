#!/bin/sh
# Shows the check a service makes when it connects (Sql.verify, SW-8008
# and SW-8012) against a throwaway PostgreSQL on 127.0.0.1. PostgreSQL's
# tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/sql-migrations/verify.sh STITCHWORT STD WORK [PORT]
#
# STITCHWORT is the compiler's binary, STD its standard library's folder,
# and WORK a folder that doesn't exist yet (delete it afterwards); PORT
# defaults to 55808. The server is stopped by its own pg_ctl. What it
# prints is verify-output.txt, but for the times.
set -u
stitchwort=$1
std=$2
work=$3
port=${4:-55808}
here=$(cd "$(dirname "$0")" && pwd)

mkdir -p "$work"
initdb -D "$work/data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$work/data" -l "$work/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk post
sql() { psql -h 127.0.0.1 -p "$port" -U desk -X -q -A -t -d post "$@"; }
command() { "$stitchwort" run --std-dir "$std" "$here/parcels/migrate.sw" -- "$@" 2>&1; echo "(exit $?)"; }
migrate() { "$stitchwort" run --std-dir "$std" "$here/parcels/migrate.sw" -- apply 127.0.0.1 "$port" desk post "$1" 2>&1; }
verify() { (cd "$here/parcels" && "$stitchwort" run --std-dir "$std" Post.Start.main -- 127.0.0.1 "$port" desk post 2>&1); echo "(exit $?)"; }

echo "server: $(sql -c 'show server_version')"

echo
echo "== the schema file names the migrations it was written from"
sed -n '/migrations = /,$p' "$here/parcels/src/Post/Schema.sw"
echo "schema --check, with the migrations as they are:"
command schema --check 127.0.0.1 "$port" desk "$here/parcels/migrations" "$here/parcels/src/Post/Schema.sw" Post | sed "s|$here/||g"

echo
echo "== a migration is edited (a comment added) and the schema file not written again"
mkdir "$work/edited"
cp "$here/parcels/migrations/0001_parcels.sql" "$here/parcels/migrations/0002_sender.sql" "$work/edited/"
echo "-- the one who pays" >> "$work/edited/0002_sender.sql"
command schema --check 127.0.0.1 "$port" desk "$work/edited" "$here/parcels/src/Post/Schema.sw" Post | sed "s|$here/||g; s|$work/|WORK/|g"

echo
echo "== an empty database: nothing has run"
verify

echo
echo "== a database behind the program: only the first migration has run"
mkdir "$work/first"
cp "$here/parcels/migrations/0001_parcels.sql" "$work/first/"
migrate "$work/first"
verify

echo
echo "== every migration has run: three starts"
migrate "$here/parcels/migrations"
verify
verify
verify

echo
echo "== things done to the database by hand that only deserve a line"
sql -c "alter table couriers add column phone text" \
  -c "create domain price as numeric default 0" \
  -c "alter table couriers add column fee price not null" \
  -c "create table audit (id bigint primary key, said text)" \
  -c "create index parcels_sender on parcels (sender)" \
  -c "alter table events add constraint kind_said check (kind <> '')"
verify

echo
echo "== things done by hand under which the model would be wrong"
sql -c "create function touch() returns trigger language plpgsql as 'begin return new; end'" \
  -c "create trigger parcels_touch before update on parcels for each row execute function touch()" \
  -c "create rule couriers_stay as on delete to couriers do instead nothing" \
  -c "alter table events enable row level security" \
  -c "alter table events drop constraint events_parcel_fkey" \
  -c "alter table events add constraint events_parcel_fkey foreign key (parcel) references parcels (id) on delete cascade" \
  -c "alter table parcels alter column grams type integer" \
  -c "alter table parcels alter column delivered drop not null" \
  -c "alter table parcels drop constraint parcels_tracking_key" \
  -c "alter table couriers add column region text not null default 'north'" \
  -c "alter table couriers alter column region drop default" \
  -c "create domain needed as numeric not null" \
  -c "create domain wanted as needed" \
  -c "alter table events add column toll wanted" \
  -c "create unique index couriers_name on couriers (name)" \
  -c "create collation nocase (provider = icu, locale = 'und-u-ks-level2', deterministic = false)" \
  -c "alter table parcels alter column sender type text collate nocase"
verify

echo
echo "== a database ahead of the program, and the edited migration run on another"
createdb -h 127.0.0.1 -p "$port" -U desk ahead
cp "$here/parcels/migrations/0001_parcels.sql" "$work/edited/0001_parcels.sql"
echo "create table late (id bigint primary key);" > "$work/edited/0003_late.sql"
"$stitchwort" run --std-dir "$std" "$here/parcels/migrate.sw" -- apply 127.0.0.1 "$port" desk ahead "$work/edited" 2>&1
(cd "$here/parcels" && "$stitchwort" run --std-dir "$std" Post.Start.main -- 127.0.0.1 "$port" desk ahead 2>&1); echo "(exit $?)"

pg_ctl stop -m fast -D "$work/data" > /dev/null
