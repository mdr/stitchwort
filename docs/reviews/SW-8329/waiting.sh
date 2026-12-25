#!/bin/sh
# Who else waits while a request tries again (SW-8329), on a throwaway
# server on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8329/waiting.sh STITCHWORT STD WORK PORT TRIES...
#
# For each number of tries: the time of `GET /ping`, which asks the
# database nothing, by itself and 5 ms after a request that conflicts on
# every try; and what a stop asked for during such a request does.
set -u
stitchwort=$1; std=$2; work=$3; port=$4; shift 4; web=$((port + 1))
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work"
. "$here/../SW-8230/server.sh"
sql -d desk > /dev/null << SQL
create role rival login superuser;
create extension dblink;
create table shows (id bigint primary key, held bigint not null,
  constraint apart exclude using btree (held with =) where (id > 1));
insert into shows values (1, 0), (2, 2), (3, 3);
create function rival(what text) returns bigint language plpgsql as \$\$
begin
  perform dblink_exec('host=127.0.0.1 port=$port dbname=desk user=rival options=''-c default_transaction_isolation=serializable''', what);
  return 1;
end \$\$;
SQL
time_of() { curl -s -o /dev/null -w '%{http_code} %{time_total}' -X "$1" "127.0.0.1:$web/$2" | awk '{ printf "%d in %.1f ms", $1, $2 * 1000 }'; }
start() {
  : > "$work/out"
  "$stitchwort" run --std-dir "$std" "$here/waiting.sw" -- "$port" "$web" "$1" >> "$work/out" 2>&1 &
  service=$!
  until grep -q 'listening\|error' "$work/out"; do sleep 0.2; done
}
for tries in "$@"; do
  echo "== tries $tries"
  start "$tries"
  time_of GET ping > /dev/null; time_of GET count > /dev/null; time_of POST fight > /dev/null
  echo "  alone: GET /ping $(time_of GET ping), GET /count $(time_of GET count)"
  for turn in 1 2 3 4 5; do
    time_of POST fight > "$work/fight" & fight=$!
    sleep 0.005
    ping=$(time_of GET ping); wait $fight
    echo "  POST /fight $(cat "$work/fight"); GET /ping sent 5 ms after it: $ping"
  done
  echo "  POST /stay, refused for good: $(time_of POST stay), $(time_of POST stay), $(time_of POST stay)"
  time_of POST fight > "$work/fight" & fight=$!
  sleep 0.03
  asked=$(date +%s%N); kill -TERM $service; wait $service; ended=$?
  echo "  asked to stop during a fight: ended with $ended after $((($(date +%s%N) - asked) / 1000000)) ms; the fight: $(wait $fight; cat "$work/fight")"
  grep 'busy\|asked' "$work/out" | tail -1 | sed 's/^/  the log: /'
done
pg_ctl stop -m fast -D "$work/data" > /dev/null
