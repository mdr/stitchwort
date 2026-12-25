#!/bin/sh
# What Postgres.Connection.transaction answers when a constraint refuses a
# row for one its transaction can't see (SW-8333), on a throwaway server on
# 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8333/lower.sh STITCHWORT STD WORK [PORT]
#
# WORK is a folder that doesn't exist yet. After each answer: how many of
# each error PostgreSQL gave the program, one for each run that failed.
set -u
stitchwort=$1; std=$2; work=$3; port=${4:-55641}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work"
. "$here/../SW-8230/server.sh"
trap 'pg_ctl stop -m fast -D "$work/data" > /dev/null' EXIT
sql -d desk -c "alter system set log_line_prefix = '%u %e '" -c "select pg_reload_conf()" > /dev/null
# Without gssencmode=disable the server's process at times hangs in macOS's
# Kerberos library, which doesn't bear being called after a fork.
sql -d desk > /dev/null << SQL
create role rival login superuser;
create extension dblink;
create table people (id bigint primary key, email text not null unique);
create table bookings (id bigint primary key, starts bigint not null, ends bigint not null,
  constraint one_party exclude using gist (int8range(starts, ends) with &&));
create function rival(what text) returns text language sql as \$\$
  select dblink_exec('host=127.0.0.1 port=$port dbname=desk user=rival gssencmode=disable options=''-c default_transaction_isolation=serializable''', what)
\$\$;
SQL
# try TITLE CASE
try() {
  echo "== $1 ($2)"
  sql -d desk -c "truncate people, bookings" -c "insert into people values (1, 'one')" \
    -c "insert into bookings values (1, 10, 20)" > /dev/null
  lines=$(wc -l < "$work/server.log")
  (cd "$work" && "$stitchwort" run --std-dir "$std" "$here/lower.sw" -- "$port" "$2" 2>&1) | grep -v '^note: checking'
  echo "  errors: $(tail -n +$((lines + 1)) "$work/server.log" | sed -n 's/^desk \([0-9A-Z]*\) ERROR: .*/\1/p' \
    | sort | uniq -c | tr -s '\n ' ' ')"
}
try "looks for an address, a rival takes it, sets it" set
try "the same, the rival having looked first" set-looked
try "looks for an address, a rival takes it, inserts it" insert
try "the same, without looking" insert-unlooked
try "an exclusion constraint, the body looking first" exclusion
try "a row in the way that was always there, the body not looking" stays
sql -d desk -c "alter table people drop constraint people_email_key" \
  -c "alter table people add constraint people_email_key unique (email) deferrable initially deferred" > /dev/null
try "a unique column checked only at COMMIT" set-late
