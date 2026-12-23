#!/usr/bin/env zsh
# measure.sh STITCHWORT PROBE...: instructions a step of each probe, built
# with --native --optimize: (201,000 steps - 1,000 steps) / 200,000.
# `twins` counts handler removal's lines; 0 means it declined.
here=${0:A:h}; sw=$1; shift; out=$(mktemp -d)
count() { /usr/bin/time -l $out/$1 $2 2>&1 | awk '/instructions retired/{print $1}' }
for p in $@; do
  STITCHWORT_DIRECT_SIZES=1 $sw build --native --optimize $here/$p.sw -o $out/$p 2> $out/$p.log || { echo "$p: build failed"; continue }
  a=$(count $p 1000); b=$(count $p 201000)
  echo "$p: $(( (b - a) / 200000 )) instructions a step, twins $(grep -c '\[handled\]' $out/$p.log)"
done
