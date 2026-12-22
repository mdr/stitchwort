#!/bin/zsh
# m.sh NAME TARGET PROGRAM [ARGS]: build TARGET (a .sw file, or an Aoc function) with the
# scratch compiler, check its output against bench/compare/PROGRAM/expected.txt, and print
# the least instructions of two runs (/usr/bin/time -l), in G, and peak memory.
# S is a scratch folder holding a copy of the compiler (stitchwort) and of the runtime library it was
# built with (libstitchwort_standalone.a); W is the checkout; inputs for disk, expressions and scan are
# the scaled ones `bench/compare/compare.sh` writes to the main checkout's target/compare/inputs.
S=${S:?a scratch folder}
W=${W:?the checkout}
name=$1; target=$2; prog=$3; shift 3
case $prog in
  disk) input=/Users/agent/repos/mdr/stitchwort/target/compare/inputs/disk.txt;;
  dijkstra) input=$W/aoc/inputs/2021/day15.txt;;
  memory-game) input=$W/aoc/inputs/2020/day15.txt;;
  expressions) input=/Users/agent/repos/mdr/stitchwort/target/compare/inputs/expressions.txt;;
  scan) input=/Users/agent/repos/mdr/stitchwort/target/compare/inputs/scan.txt;;
esac
exe=$S/exe-$name; export STITCHWORT_RUNTIME=$S/libstitchwort_standalone.a
if [[ $target == Aoc.* ]]; then
  (cd $W/aoc && STITCHWORT_JOBS=2 nice -n 19 $S/stitchwort build --native $target -o $exe) > $S/build-$name.log 2>&1 || { echo "$name BUILD FAILED"; tail -5 $S/build-$name.log; exit 1; }
else
  STITCHWORT_JOBS=2 nice -n 19 $S/stitchwort build --native $target -o $exe > $S/build-$name.log 2>&1 || { echo "$name BUILD FAILED"; tail -15 $S/build-$name.log; exit 1; }
fi
best=0; mem=0
for run in 1 2; do
  out=$( { nice -n 19 /usr/bin/time -l $exe "$@" < $input > $S/out-$name.txt; } 2>&1 )
  cmp -s $S/out-$name.txt $W/bench/compare/$prog/expected.txt || { echo "$name WRONG OUTPUT"; head -3 $S/out-$name.txt; exit 1; }
  i=$(print -r -- $out | awk '/instructions retired/{print $1}')
  m=$(print -r -- $out | awk '/maximum resident/{print $1}')
  if (( best == 0 || i < best )); then best=$i; mem=$m; fi
done
printf "%-28s %7.2f G  %5d MB  ok\n" $name $((best/1e9)) $((mem/1048576))
