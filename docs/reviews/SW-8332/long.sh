#!/bin/sh
# Long writes, lock waits and a stop (SW-8332), on a throwaway server on
# 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8332/long.sh STITCHWORT STD WORK PORT
#
# After each request: its answer and time, how many times the write was
# saved, and what the service logged. Run it with a library from before
# the change and one from after.
set -u
stitchwort=$1; std=$2; work=$3; port=$4; web=$((port + 1))
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work"
. "$here/../SW-8230/server.sh"
sql -d desk > /dev/null << 'SQL'
create table shows (id bigint primary key, held bigint not null);
insert into shows values (1, 0), (2, 0);
create table pause (seconds float not null);
insert into pause values (0);
create table saves (id bigint);
create function slow() returns trigger language plpgsql security definer as $$
begin
  perform pg_sleep((select seconds from pause));
  insert into saves values (new.id);
  return new;
end $$;
create trigger slow after update on shows for each row when (new.id = 1) execute function slow();
create constraint trigger slow_late after update on shows deferrable initially deferred
  for each row when (new.id = 2) execute function slow();
create role hurried login;
grant select, update on shows to hurried;
alter role hurried set statement_timeout = '2s';
SQL
saves() { sql -d desk -c 'select count(*) from saves'; }
start() {
  : > "$work/out"
  "$stitchwort" run --std-dir "$std" "$here/long.sw" -- "$port" "$web" "$1" >> "$work/out" 2>&1 &
  service=$!
  until grep -q 'listening\|error\|stop:' "$work/out"; do sleep 0.2; done
  grep 'error\|stop:' "$work/out"
}
logged() { grep '^[45][0-9][0-9] ' "$work/out" | sed 's/^/    the log: /'; : > "$work/out"; }
# post PATH SECONDS: one request, whose write pauses so long
post() {
  sql -d desk -c "update pause set seconds = $2" > /dev/null; before=$(saves)
  answer=$(curl -s -o /dev/null -w '%{http_code} after %{time_total} s' -X POST "127.0.0.1:$web/$1")
  echo "  POST /$1 with a pause of $2 s: $answer; saved $(($(saves) - before)) times"; logged
}
# held PATH SECONDS: one request while another connection holds the row
held() {
  sql -d desk -c 'update pause set seconds = 0' > /dev/null
  sql -d desk -c "begin; select held from shows where id = 1 for update; update shows set held = held where id = 1; select pg_sleep($2); commit" > /dev/null & rival=$!
  sleep 0.5; before=$(saves)
  answer=$(curl -s -o /dev/null -w '%{http_code} after %{time_total} s' -X POST "127.0.0.1:$web/$1")
  wait $rival
  echo "  POST /$1 while another connection holds the row for $2 s: $answer; saved $(($(saves) - before)) times, the other's one included"; logged
}
# stopped PATH SECONDS: a stop asked for one second into the write
stopped() {
  sql -d desk -c "update pause set seconds = $2" > /dev/null; before=$(saves)
  curl -s -o /dev/null -w '%{http_code}' -X POST "127.0.0.1:$web/$1" > "$work/answer" & client=$!
  sleep 1; asked=$(date +%s%N); kill -TERM $service; wait $service; ended=$?
  took=$((($(date +%s%N) - asked) / 1000000)); wait $client; sleep "$2"; sleep 1
  echo "  a stop during POST /$1 with a pause of $2 s: ended with $ended after $took ms; the client got $(cat "$work/answer") (000 is no answer); saved $(($(saves) - before)) times"; logged
}
echo "== the user desk, which has no limit of its own"
start desk
post alone 0; post alone 7; post within 7; post late 7
held alone 3; held alone 7
stopped alone 12; start desk; stopped within 12; start desk; stopped late 12
echo "== the user hurried, whose statement_timeout is 2 s"
start hurried
post alone 1; post alone 3
kill -TERM $service; wait $service
pg_ctl stop -m fast -D "$work/data" > /dev/null
