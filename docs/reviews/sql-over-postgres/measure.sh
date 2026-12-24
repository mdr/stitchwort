#!/bin/sh
# measure.sh STITCHWORT STD-DIR: memory of N transactions against the table server.
for count in 10000 100000; do
  for which in plain sql; do
    for mode in --native --machine; do
      echo "== $mode $which $count"
      nice -n 15 /usr/bin/time -l timeout 250 "$1" run $mode --std-dir "$2" steady.sw -- $which $count 2>&1 |
        grep -E 'transactions|maximum resident| real|rror|overflow|panic'
    done
  done
done
echo DONE
