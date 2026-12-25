#!/bin/sh
# SW-8342: two psql sessions meet at a row of a partitioned table: WORK [PORT],
# an absolute path. The second waits for the first to commit. See README.md.
set -u
work=$1; port=${2:-55640}; here=$(cd "$(dirname "$0")" && pwd)
rm -rf "$work"; mkdir -p "$work"
initdb -D "$work/data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$work/data" -l "$work/server.log" -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
q() { psql -h 127.0.0.1 -p $port -U desk -X -A -d postgres -v VERBOSITY=verbose "$@" 2>&1 | grep -v "^NOTICE\|^LOCATION"; }
q -q -f "$here/tables.sql"
# race NAME FIRST SECOND: FIRST in a transaction that commits while SECOND waits.
race() {
  q -q -c "truncate bookings cascade" -c "insert into bookings values (1, 10, 20, 'a'), (2, 30, 40, 'b')"
  echo "== $1"; for level in "serializable" "read committed"; do
  (q -q -c "begin isolation level $level" -c "$2" -c "select pg_sleep(1)" -c "commit" > "$work/a") & a=$!
  sleep 0.4
  echo "-- $level:"; q -q -t -c "begin isolation level $level" -c "select count(*) from bookings" -c "$3" -c "commit" | grep -v '^LOCATION'
  wait $a; grep ERROR "$work/a"
  q -q -t -c "select 'left: ' || string_agg(b::text, ' ' order by id) from bookings b"
  q -q -c "truncate bookings cascade" -c "insert into bookings values (1, 10, 20, 'a'), (2, 30, 40, 'b')"; done
}
race "moved, updated" "update bookings set id = 7 where id = 1" "update bookings set ends = 99 where id = 1"
race "moved, moved" "update bookings set id = 7 where id = 1" "update bookings set id = 8 where id = 1"
race "moved, deleted" "update bookings set id = 7 where id = 1" "delete from bookings where id = 1"
race "changed, moved" "update bookings set ends = 77 where id = 1" "update bookings set id = 7 where id = 1"
race "moved, its new key inserted" "update bookings set id = 7 where id = 1" "insert into bookings values (7, 1, 2, 'c') on conflict do nothing"
race "moved, its old key inserted" "update bookings set id = 7 where id = 1" "insert into bookings values (1, 1, 2, 'c') on conflict do nothing"
race "moved, referred to" "update bookings set id = 7 where id = 1" "insert into notes values (1, 1)"
race "referred to, moved" "insert into notes values (1, 1)" "update bookings set id = 7 where id = 1"
echo "== no partition"; q -c "insert into bookings values (15, 1, 2, 'c') on conflict do nothing" -c "update bookings set id = 15 where id = 1"
pg_ctl stop -m fast -D "$work/data" > /dev/null
echo "all done"
