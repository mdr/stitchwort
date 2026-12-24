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
pg_ctl stop -m fast -D "$data" > /dev/null
