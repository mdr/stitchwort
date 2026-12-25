#!/bin/sh
# Two, four and eight copies that fight for one row (SW-8329), on a
# throwaway server on 127.0.0.1:
#
#   nix shell --inputs-from . nixpkgs#postgresql -c sh docs/reviews/SW-8329/contend.sh STITCHWORT STD WORK PORT IDLE TRIES...
#
# IDLE is how long a copy is idle after each transaction, on average, in
# milliseconds. For each number of tries: the transactions that ran out of
# them, and the median, the 99th in a hundred and the longest time of all
# of them, in milliseconds. COUNT (300) transactions a copy; `apart` gives
# each copy a row of its own, far from the others'.
set -u
stitchwort=$1; std=$2; work=$3; port=$4; idle=$5; shift 5; count=${COUNT:-300}; web=0
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$work"
. "$here/../SW-8230/server.sh"
sql -d desk -c "create table shows (id bigint primary key, held bigint not null)" \
  -c "insert into shows select n, 0 from generate_series(1, 20000) n" -c "vacuum analyze shows" > /dev/null
conflicts() { grep -c 'ERROR:  could not serialize' "$work/server.log"; }
# round WORDS COPIES TRIES SPREAD
round() {
  start=$(($(date +%s) + 3)); copy=0; rm -f "$work"/copy.*; pids=""; before=$(conflicts)
  while [ $copy -lt "$2" ]; do
    "$stitchwort" run --std-dir "$std" "$here/contend.sw" -- "$port" $((1 + copy * $4)) "$count" "$3" "$idle" $start \
      > "$work/copy.$copy" 2>&1 &
    pids="$pids $!"; copy=$((copy + 1))
  done
  wait $pids
  cat "$work"/copy.* | sort -k2 -n | awk -v words="tries $3, $2 copies$1" -v conflicts=$(($(conflicts) - before)) '
    { all[NR] = $2 / 1000 } $1 == "out" { out++ } $1 != "out" && $1 != "saved" { odd++ }
    END { printf "%s: %d of %d ran out, %d conflicts; median %.1f, 99th %.1f, longest %.1f ms%s\n", words, out, NR,
      conflicts, all[int((NR + 1) / 2)], all[int(NR * 0.99)], all[NR], odd ? "; " odd " odd lines" : "" }'
}
"$stitchwort" run --std-dir "$std" "$here/contend.sw" -- "$port" 1 1 3 0 0 > /dev/null 2>&1
for tries in "$@"; do
  for copies in 2 4 8; do round "" $copies "$tries" 0; done
  round " apart" 4 "$tries" 2000
done
pg_ctl stop -m fast -D "$work/data" > /dev/null
