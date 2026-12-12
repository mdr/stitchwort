#!/usr/bin/env bash
# The constraint solver's benchmark (docs/proposals/array-solver.md, section 7): builds the
# entries of Aoc.Year2026.Day09.Bench natively and runs each on day 9's input ROUNDS times,
# printing its answer, the best user CPU time and that run's peak memory.
# Usage: bench/solver/bench.sh STITCHWORT [ROUNDS]
set -euo pipefail

sw=$1
rounds=${2:-3}
root=$(cd "$(dirname "$0")/../.." && pwd)
out=$root/target/solver-bench
input=$root/aoc/inputs/2026/day09.txt
mkdir -p "$out"

# /usr/bin/time's report: user CPU as "user S"; peak memory in bytes on macOS (-l), in kilobytes
# on Linux (GNU time's %M).
if [[ $(uname) == Darwin ]]; then
  time_flags=(-p -l)
  peak_mb() { awk '/maximum resident set size/ { printf "%d", $1 / 1048576 }' "$1"; }
else
  time_flags=(-f $'user %U\n%M peak kB')
  peak_mb() { awk '/peak kB/ { printf "%d", $1 / 1024 }' "$1"; }
fi
user_s() { awk '/^user / { print $2 }' "$1"; }

echo "load: $(uptime | sed 's/.*load averages*: //')"
for entry in part1 part2 readingOrder; do
  exe=$out/$entry
  (cd "$root/aoc" && "$sw" build --native "Aoc.Year2026.Day09.Bench.$entry" -o "$exe")
  best=""
  best_mb=""
  answer=""
  for _ in $(seq "$rounds"); do
    report=$out/$entry.time
    answer=$(/usr/bin/time "${time_flags[@]}" "$exe" < "$input" 2> "$report")
    seconds=$(user_s "$report")
    if [[ -z $best ]] || awk -v a="$seconds" -v b="$best" 'BEGIN { exit !(a < b) }'; then
      best=$seconds
      best_mb=$(peak_mb "$report")
    fi
  done
  printf '%-13s %-28s best of %s: %6.2f s user, %4s MB peak\n' "$entry" "$answer" "$rounds" "$best" "$best_mb"
done
