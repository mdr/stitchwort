#!/bin/sh
# The guide's theatre (docs/guide/examples/theatre.sw) as a service on
# PostgreSQL: two copies, and rounds of bookings and payments at the moment a
# hold runs out, for the design that goes by the clock and the one that
# doesn't (SW-8330). A throwaway server on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql nixpkgs#python3 -c \
#     sh docs/reviews/SW-8330/rounds.sh STITCHWORT STD WORK [ROUNDS] [PAUSES] [SEED]
#
# WORK is a folder that doesn't exist yet, and every path is absolute. CACHE,
# if set, is a check cache to use again (the first check takes minutes). The
# handlers are the example's text. Two things are changed in the copy made in
# WORK: a hold lasts 150 ms, and with a pause (PAUSES, in milliseconds,
# default "0 20") each request waits up to that long before it uses the
# database, after it has read the clock if it reads it: the same in both
# designs.
set -u
stitchwort=$1; std=$2; work=$3; rounds=${4:-300}; pauses=${5:-0 20}; seed=${6:-1}; length=150
cache=${CACHE:-$work/cache}
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$work" || exit 1
free_port() { python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])'; }
port=$(free_port)
initdb -D "$work/data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$work/data" -l "$work/server.log" -o "-c listen_addresses=127.0.0.1 -c port=$port \
  -c unix_socket_directories= -c track_commit_timestamp=on -c log_line_prefix=%e:" > /dev/null || exit 1
first=''; copy=''
trap 'kill $first $copy 2> /dev/null; pg_ctl stop -m fast -D "$work/data" > /dev/null' EXIT
createdb -h 127.0.0.1 -p "$port" -U desk desk
psql -h 127.0.0.1 -p "$port" -U desk -X -q -d desk << 'SQL' || exit 1
create table holds (id bigint generated always as identity primary key, until timestamptz);
create table log (seq bigserial, xid xid8 not null, what text not null, id bigint not null, until timestamptz);
-- It reads nothing, so it gives PostgreSQL no conflict that wasn't there.
create function logged() returns trigger language plpgsql as $$
begin
  if tg_op = 'DELETE' then
    insert into log (xid, what, id, until) values (pg_current_xact_id(), tg_op, old.id, old.until);
  else
    insert into log (xid, what, id, until) values (pg_current_xact_id(), tg_op, new.id, new.until);
  end if;
  return null;
end $$;
create trigger logged after insert or update or delete on holds for each row execute function logged();
SQL

# program PAUSE: the example up to its tests, and service.sw.txt after it.
program() {
  sed -e '/^-- begin tests/,$d' -e "s/Duration.ofMinutes 10/Duration.ofMillis $length/" "$here/../../guide/examples/theatre.sw" > "$work/handlers.sw"
  wait_first=''
  if [ "$1" != 0 ]; then
    sed -i -e 's/^  let now := Clock.now ()$/&\n  waiting ()/' -e 's/^  let running := .*$/&\n  waiting ()/' "$work/handlers.sw"
    wait_first='  waiting ()'
  fi
  {
    grep '^import' "$work/handlers.sw"; grep '^import' "$here/service.sw.txt"
    printf '%s\n' '' '--| Up to so many milliseconds, by the last digits of the clock.' 'def waiting (): {Clock} () :=' \
      "  Clock.pause (Duration.ofMillis ((Clock.now ()).toMicros.modNat ($1 + 1)))" ''
    grep -v '^import' "$work/handlers.sw"
    printf '%s\n' '' '--| A payment that reads no clock, after the same wait.' \
      'def paidAfterWaiting (id: Nat): {Clock, Sql Theatre, Fail, Throw ApiError} Response :=' ${wait_first:+"$wait_first"} '  paid id' ''
    grep -v '^import' "$here/service.sw.txt"
  } > "$work/service-$1.sw"
}
# copy PAUSE HOW: one more copy of the service, its port in $web and its process in $copy.
copy() {
  web=$(free_port); out="$work/$2-$1-$web"
  "$stitchwort" run --std-dir "$std" --cache-dir "$cache" "$work/service-$1.sw" -- "$port" "$web" "$2" > "$out" 2>&1 &
  copy=$!
  until grep -q listening "$out"; do
    kill -0 $copy 2> /dev/null || { echo "the service stopped:"; cat "$out"; exit 1; }
    sleep 0.2
  done
}
for pause in $pauses; do
  program "$pause"
  for how in clock kept; do
    copy "$pause" $how; first=$copy; ports=$web
    copy "$pause" $how
    lines=$(wc -l < "$work/server.log")
    echo "== $how, a pause of up to $pause ms"
    python3 "$here/rounds.py" "$rounds" $length "$pause" "$seed" "$port" $ports "$web"
    kill $first $copy; wait $first $copy 2> /dev/null; first=''; copy=''
    echo "  PostgreSQL's errors: $(tail -n +$((lines + 1)) "$work/server.log" | sed -n 's/^\([0-9A-Z]*\):ERROR: .*/\1/p' | sort | uniq -c | tr -s '\n ' ' ')"
    echo "  the copies' lines on failures: $(cat "$work/$how-$pause-"* | grep -c '^500')"
  done
done
