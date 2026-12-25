#!/bin/sh
# A column whose type has a Spelling, through Sql.overPostgres (SW-8454):
# words.sw on a throwaway PostgreSQL. PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/sql-over-postgres/words.sh STITCHWORT DATA [PORT]
#
# STITCHWORT is the compiler's binary, DATA a folder that doesn't exist yet
# (the server's files; delete it afterwards). The server is stopped by
# this script. What it prints is words-output.txt.
set -u
stitchwort=$1
data=$2
port=${3:-55994}
here=$(cd "$(dirname "$0")" && pwd)
ask() { psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "$1"; }

initdb -D "$data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$data" -l "$data/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk desk
ask "select version()"
ask "create table members (id bigint primary key, role text not null, was text)"
echo "== written and read"
"$stitchwort" run "$here/words.sw" -- "$port" write
echo "as psql reads them:"
ask "select id, role, coalesce(was, 'NULL') from members order by id"
echo "== an unknown word in a column that is never null"
ask "insert into members values (4, 'boss', null)"
"$stitchwort" run "$here/words.sw" -- "$port" read
echo "== an unknown word, by its capital, in a column that may be null"
ask "update members set role = 'owner', was = 'Reader' where id = 4"
"$stitchwort" run "$here/words.sw" -- "$port" read
echo "== the empty text is no null"
ask "update members set was = '' where id = 4"
"$stitchwort" run "$here/words.sw" -- "$port" read
echo "== a role that may be null, and is"
ask "alter table members alter column role drop not null"
ask "update members set role = null, was = null where id = 4"
"$stitchwort" run "$here/words.sw" -- "$port" read
echo "== checks, as PostgreSQL shows them"
shown() {
  ask "drop table if exists t" 2> /dev/null > /dev/null
  ask "create table t (role $1 constraint c check ($2))" > /dev/null
  "$stitchwort" run "$here/words.sw" -- checks "$(ask "select pg_get_constraintdef(oid) from pg_constraint where conname = 'c'")"
}
shown text "role in ('owner', 'editor', 'reader')"
shown text "role = any (array['owner', 'editor'])"
shown text "role in ('owner')"
shown text "role in ('two words', 'a, b')"
shown text "role in ('it''s', 'reader')"
shown text "role is null or role in ('owner')"
shown "varchar(9)" "role in ('owner', 'editor')"
pg_ctl stop -m fast -D "$data" > /dev/null
