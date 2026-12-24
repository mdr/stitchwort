#!/bin/sh
# Refusals for rows pointed at, through Sql.overPostgres (SW-8044):
# refused.sw on a throwaway PostgreSQL. PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql -c sh docs/reviews/sql-over-postgres/refused.sh STITCHWORT DATA [PORT]
#
# STITCHWORT is the compiler's binary, DATA a folder that doesn't exist yet
# (the server's files; delete it afterwards). The server is stopped by
# this script. What it prints is refused-output.txt.
set -u
stitchwort=$1
data=$2
port=${3:-55487}
here=$(cd "$(dirname "$0")" && pwd)

initdb -D "$data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$data" -l "$data/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk desk
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select version()"
# The foreign keys are named by hand: nothing in the library leans on PostgreSQL's names for them.
psql -h 127.0.0.1 -p "$port" -U desk -d desk -q -c "create table books (id bigint primary key); create table loans (id bigint primary key, book bigint not null constraint a_loan_is_of_a_book references books (id)); create table slips (id bigint generated always as identity primary key, book bigint not null constraint a_slip_is_for_a_book references books (id)); insert into books values (1), (2); insert into loans values (1, 1)"
"$stitchwort" run "$here/refused.sw" -- "$port"
echo "the tables as psql reads them (books; loans id|book; slips id|book):"
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select id from books order by id" | sed 's/^/  /'
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select id, book from loans order by id" | sed 's/^/  /'
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select id, book from slips order by id" | sed 's/^/  /'
echo "foreign key errors in the server's log: $(grep -c 'violates foreign key' "$data/server.log")"
# A loan some other program wrote, whose number is no Nat (SW-8181).
psql -h 127.0.0.1 -p "$port" -U desk -d desk -q -c "insert into loans values (-5, 2)"
"$stitchwort" run "$here/refused.sw" -- "$port" unread
echo "loans from 90 on as psql reads them (id|book):"
psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -c "select id, book from loans where id >= 90 order by id" | sed 's/^/  /'
# Rules the program doesn't declare, for which PostgreSQL also gives an
# insert no row: never `Taken` (SW-8230). Job 1 is (1, 'red', null).
undeclared() {
  echo "$1:"
  psql -h 127.0.0.1 -p "$port" -U desk -d postgres -q -c "drop database if exists bikes" 2> /dev/null
  createdb -h 127.0.0.1 -p "$port" -U desk bikes
  printf '%s;\n' "create table jobs (id bigint primary key, bike text not null, owner text)" "$2" |
    psql -h 127.0.0.1 -p "$port" -U desk -d bikes -q
  shift 2
  "$stitchwort" run "$here/taken.sw" -- "$port" bikes "$@"
}
undeclared "a unique bike, declared" "create unique index one_bike on jobs (bike)" bike given red ""
undeclared "a unique index that takes RED for red" "create collation nocase (provider = icu, locale = 'und-u-ks-level2', deterministic = false); create unique index one_bike on jobs (bike collate nocase)" bike given RED ""
undeclared "the same, accepted by name" "create collation nocase (provider = icu, locale = 'und-u-ks-level2', deterministic = false); create unique index one_bike on jobs (bike collate nocase)" bike given RED "" "jobs: the unique index one_bike compares by the collation nocase, which is nondeterministic: it takes texts for equal that the model holds apart, so it refuses rows the model saves"
undeclared "a unique bike that includes the owner, declared as a key of both" "create unique index one_bike on jobs (bike) include (owner)" both given red ada
undeclared "a unique bike the program doesn't declare, its tables not given" "create unique index one_bike on jobs (bike)" hidden left red ""
undeclared "an exclusion constraint, accepted by name" "alter table jobs add constraint one_bike exclude (bike with =)" none given red "" "jobs: the constraint one_bike: EXCLUDE USING btree (bike WITH =)"
undeclared "a number already used, of a database that makes them" "drop table jobs; create table jobs (id bigint generated always as identity primary key, bike text not null, owner text); insert into jobs overriding system value values (1, 'red', null)" numbered left blue ""
pg_ctl stop -m fast -D "$data" > /dev/null
