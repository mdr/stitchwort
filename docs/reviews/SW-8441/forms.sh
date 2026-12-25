#!/bin/sh
# How PostgreSQL shows a check (`pg_get_constraintdef`), for each check in
# forms.txt, and again after the shown text was made a check, as a restore
# from a dump does ("again:", where that differs). Sql/CheckText.sw reads
# these. PostgreSQL's tools must be on PATH:
#
#   nix shell nixpkgs#postgresql_18 -c sh docs/reviews/SW-8441/forms.sh DATA [PORT]
#
# DATA is a folder that doesn't exist yet (delete it afterwards). The server
# is stopped by this script. What it prints is forms-output.txt, the same on
# 18.6 and 17.11.
set -u
data=$1
port=${2:-55995}
here=$(cd "$(dirname "$0")" && pwd)

initdb -D "$data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$data" -l "$data/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk desk
{
  cat << 'SQL'
create table t (role text, code varchar(9), bare varchar, "Odd Name" text, fixed char(5),
  n bigint, m bigint not null, i integer, s smallint, d date, at timestamptz, ts timestamp,
  flag boolean not null, f double precision, num numeric, tx text not null, "load.grams" bigint);
create function shown() returns text language sql as
  $$ select pg_get_constraintdef(oid) from pg_constraint where conname = 'c' $$;
create function show_check(rule text) returns text language plpgsql as $$
declare first text; again text;
begin
  execute 'alter table t add constraint c check (' || rule || ')';
  first := shown();
  execute 'alter table t drop constraint c';
  execute 'alter table t add constraint c ' || first;
  again := shown();
  execute 'alter table t drop constraint c';
  return rule || E'\n  ' || first || case when again = first then '' else E'\n  again: ' || again end;
end $$;
SQL
  sed 's/.*/select show_check($rule$&$rule$);/' "$here/forms.txt"
} | psql -h 127.0.0.1 -p "$port" -U desk -d desk -At -q
pg_ctl stop -m fast -D "$data" > /dev/null
