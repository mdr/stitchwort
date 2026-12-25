#!/bin/sh
# What a write is answered when the row in its way is one its transaction
# can't see (SW-8278), on a throwaway server on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8278/clash.sh STITCHWORT STD WORK [PORT]
#
# WORK is a folder that doesn't exist yet. After each answer: how often the
# rival wrote, which is once for each run of the transaction, and how many
# of each error PostgreSQL gave the program.
#
# 25 Dec 2026: since SW-8387 a `set` asks about a unique constraint of several
# columns too, so pair-visible and timed-pair below are now Taken, asked first,
# with no 23505. See ../sql-over-postgres/README.md, "Sessions that race".
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55640}; web=0
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work"
. "$here/../SW-8230/server.sh"
sql -d desk -c "alter system set log_line_prefix = '%u %e '" -c "select pg_reload_conf()" > /dev/null
sql -d desk > /dev/null << SQL
create role rival login superuser;
create extension dblink;
create extension btree_gist;
create table teams (id bigint primary key);
create table people (id bigint primary key, email text not null unique, team bigint references teams);
create table bookings (id bigint primary key, room bigint not null, starts bigint not null, ends bigint not null,
  constraint one_party exclude using gist (room with =, int8range(starts, ends) with &&));
create table slots (id bigint primary key, day bigint not null, room bigint not null, unique (day, room));
create sequence runs;
create function rival(what text) returns bigint language plpgsql as \$\$
begin
  perform dblink_exec('host=127.0.0.1 gssencmode=disable port=$port dbname=desk user=rival options=''-c default_transaction_isolation=serializable''', what);
  return nextval('runs');
end \$\$;
create function rival_first() returns trigger language plpgsql as \$\$
begin perform rival(tg_argv[0]); return null; end \$\$;
SQL
reset() {
  sql -d desk -c "truncate teams, people, bookings, slots" -c "alter sequence runs restart" \
    -c "insert into teams values (3)" -c "insert into people values (1, 'one', null)" \
    -c "insert into bookings values (1, 1, 10, 20)" -c "insert into slots values (1, 1, 1), (2, 1, 2)" > /dev/null
}
overlapping="bookings: the constraint one_party: EXCLUDE USING gist (room WITH =, int8range(starts, ends) WITH &&)"
# try TITLE CASE
try() {
  echo "== $1 ($2)"; reset
  lines=$(wc -l < "$work/server.log")
  "$stitchwort" run --std-dir "$std" "$here/clash.sw" -- "$port" "$2" "$overlapping" \
    "people: the trigger rival" "bookings: the trigger rival" \
    "people: the constraint people_email_key is deferrable" 2>&1
  echo "  the rival wrote $(sql -d desk -c "select case when is_called then last_value else 0 end from runs") times; errors: $(
    tail -n +$((lines + 1)) "$work/server.log" | sed -n 's/^desk \([0-9A-Z]*\) ERROR: .*/\1/p' | sort | uniq -c | tr -s '\n ' ' ')"
}
echo "== the row is there and not seen, by hand: a read after the error, in the same transaction"
reset
sql -d desk 2>&1 << SQL | sed 's/^/  /'
begin isolation level serializable;
select 'rows seen before: ' || count(*) from people where email = 'nine';
select 'the rival writes: ' || rival('insert into people values (9, ''nine'', null)');
savepoint s;
update people set email = 'nine' where id = 1;
rollback to savepoint s;
select 'rows seen after: ' || count(*) from people where email = 'nine';
commit;
select 'rows seen by the next: ' || count(*) from people where email = 'nine';
SQL
try "a unique column is set to a value a rival has just taken" set
try "the same, the rival having looked first" set-looked
try "the whole row is changed" change
try "an insert in the same place" insert
try "the primary key is set to one a rival has just taken" key
try "the row in the way is there to be seen" visible
try "an update refers to a row a rival has just deleted" refer-set
try "an insert refers to it" refer-insert
try "a delete of a row a rival has just referred to" referred-delete
try "a new key for that row" referred-key
try "an exclusion constraint accepted by name, the body looking first" exclusion
try "the same, the row in the way there to be seen, and the body writing anyway" exclusion-visible
try "a unique constraint of two columns, which a set doesn't ask about, and a row there to be seen" pair-visible
try "every run meets a new rival" chased
try "in a transaction inside another" nested
try "a body that asks for a weaker isolation first" weaker
try "300 of the exclusion, the row in the way there to be seen" timed-exclusion
try "300 of the unique constraint of two columns, the same" timed-pair
try "300 sets of a unique column that are saved" timed-saved
trigger() {
  sql -d desk -c "drop trigger if exists rival on people" -c "drop trigger if exists rival on bookings" \
    -c "create trigger rival before update on $1 for each statement execute function rival_first('$2')" 2> /dev/null
}
trigger people "insert into people values (9, ''nine'', null) on conflict do nothing"
try "outside a transaction: a unique column" alone-set
try "outside a transaction: the primary key" alone-key
trigger bookings "insert into bookings values (9, 1, 55, 65) on conflict do nothing"
try "outside a transaction: an exclusion constraint accepted by name" alone-exclusion
sql -d desk -c "drop trigger rival on bookings" -c "alter table people drop constraint people_email_key" \
  -c "alter table people add constraint people_email_key unique (email) deferrable initially deferred"
try "a unique column checked only at COMMIT, accepted by name" set-late
pg_ctl stop -m fast -D "$work/data" > /dev/null
