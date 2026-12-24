#!/bin/sh
# What PostgreSQL can have on a table that makes `insert … on conflict do
# nothing` return no row, and what the library says of it at the start and
# at the insert (SW-8230). A throwaway server on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8230/taken.sh STITCHWORT STD WORK [PORT]
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55610}; web=0
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work"
. "$here/server.sh"
n=0
# try TITLE SQL KEYS TABLES BIKE OWNER [ACCEPTED]; job 1 is (1, 'red', null).
try() {
  echo "== $1"; n=$((n + 1)); db="t$n"
  createdb -h 127.0.0.1 -p "$port" -U desk "$db"
  printf '%s;\n' "create table jobs (id bigint primary key, bike text not null, owner text)" "$2" |
    sql -d "$db" 2>&1 | sed 's/^/  psql: /'
  shift 2
  "$stitchwort" run --std-dir "$std" "$here/../sql-over-postgres/taken.sw" -- "$port" "$db" "$@" 2>&1
}
try "nothing beside the key: job 2 is another red bike" "select 1 where false" none given red ""
try "an exclusion constraint" "alter table jobs add constraint one_bike exclude (bike with =)" none given red ""
try "the same, its stop accepted by name" "alter table jobs add constraint one_bike exclude (bike with =)" none given red "" "jobs: the constraint one_bike: EXCLUDE USING btree (bike WITH =)"
try "a unique index the schema doesn't say" "create unique index one_bike on jobs (bike)" none given red ""
try "a unique column in the schema, not in the table value, which is given" "create unique index one_bike on jobs (bike)" hidden given red ""
try "the same, with no tables given" "create unique index one_bike on jobs (bike)" hidden left red ""
try "a unique index on an expression" "create unique index one_bike on jobs (lower(bike))" none given RED ""
try "a partial unique index" "create unique index one_bike on jobs (bike) where owner is null" none given red ""
try "an invalid unique index" "insert into jobs values (8, 'x', null), (9, 'x', null); create unique index concurrently one_bike on jobs (bike)" none given red ""
try "a unique column, nulls not distinct" "alter table jobs add unique nulls not distinct (owner)" owner given blue ""
try "a unique index under a collation that takes RED for red" "create collation nocase (provider = icu, locale = 'und-u-ks-level2', deterministic = false); create unique index one_bike on jobs (bike collate nocase)" bike given RED ""
try "a unique index on the bike that includes the owner, read as a key of both" "create unique index one_bike on jobs (bike) include (owner)" both given red ada
try "a trigger that drops the row" "create function drop_it() returns trigger language plpgsql as 'begin return null; end'; create trigger quiet before insert on jobs for each row when (new.id = 2) execute function drop_it()" none given red ""
try "a rule that drops the row" "create rule quiet as on insert to jobs where new.id = 2 do instead nothing" none given red ""
try "a deferrable unique constraint" "alter table jobs add unique (bike) deferrable" bike given red ""
try "numbers the database makes, behind the rows (a restore, or a number given by hand)" "drop table jobs; create table jobs (id bigint generated always as identity primary key, bike text not null, owner text); insert into jobs overriding system value values (1, 'red', null)" numbered left blue ""
try "a check the schema doesn't name" "alter table jobs add constraint no_blue check (bike <> 'blue')" none given blue ""
echo "jobs afterwards: $(sql -d "$db" -c 'select count(*) from jobs')"
pg_ctl stop -m fast -D "$work/data" > /dev/null
