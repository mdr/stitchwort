#!/bin/sh
# The parcel service (examples/accept/sql-service.sw) through a database
# outage (SW-8017): it answers, PostgreSQL is stopped and it answers 500,
# PostgreSQL is started and it answers again, without a restart of its own.
# PostgreSQL's tools and curl must be on PATH:
#
#   nix shell nixpkgs#postgresql nixpkgs#curl -c sh docs/reviews/sql-over-postgres/outage.sh STITCHWORT DATA [PORT] [HTTP-PORT]
#
# STITCHWORT is the compiler's binary, DATA a folder that doesn't exist yet
# (the server's files; delete it afterwards). The server and the service
# are stopped by this script, each by its own handle. What it prints is
# outage-output.txt.
set -u
stitchwort=$1
data=$2
port=${3:-55483}
http=${4:-55484}
here=$(cd "$(dirname "$0")" && pwd)
service="$here/../../../examples/accept/sql-service.sw"

initdb -D "$data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
start() {
  pg_ctl start -w -D "$data" -l "$data/server.log" \
    -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null
}
ask() {
  echo "$1: $(curl -s -m 20 -o /dev/null -w '%{http_code} in %{time_total} s' "http://127.0.0.1:$http$2")"
}
start || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk desk
"$stitchwort" run "$service" -- "$port" > /dev/null

"$stitchwort" run "$service" -- serve "$port" "$http" > "$data/service.log" 2>&1 &
program=$!
tries=0
until curl -s -m 2 -o /dev/null "http://127.0.0.1:$http/couriers/grams" || [ "$tries" -ge 60 ]; do
  tries=$((tries + 1))
  sleep 1
done

ask "the database up, an owner's parcels" /owners/ada/parcels
pg_ctl stop -m fast -D "$data" > /dev/null
ask "the database stopped, the same" /owners/ada/parcels
ask "stopped, a courier's grams" /couriers/7/grams
echo "stopped, a delivery: $(curl -s -m 20 -o /dev/null -w '%{http_code} in %{time_total} s' -X POST "http://127.0.0.1:$http/parcels/3/delivery")"
start || exit 1
ask "the database started, an owner's parcels" /owners/ada/parcels
echo "started, a delivery: $(curl -s -m 20 -o /dev/null -w '%{http_code} in %{time_total} s' -X POST "http://127.0.0.1:$http/parcels/3/delivery")"
ask "a courier's grams" /couriers/7/grams

kill "$program"
wait "$program"
echo "the service's own lines:"
sed 's/^/  /' "$data/service.log"
pg_ctl stop -m fast -D "$data" > /dev/null
