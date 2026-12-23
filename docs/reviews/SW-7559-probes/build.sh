#!/bin/zsh
# build.sh NAME [EDITSCRIPT SUFFIX]: builds NAME.sw here, or the benchmark NAME, to $OUT/v/NAME[.SUFFIX],
# the C kept in $OUT/c. STITCHWORT names the compiler (its runtime library beside it).
H=${0:A:h}; P=${OUT:?}; mkdir -p $P/v; src=$H/$1.sw; [[ -f $src ]] || src=$H/../../../bench/compare/$1/main.sw
o=$1${3:+.$3}; rm -rf $P/c/$o; mkdir -p $P/c/$o
CAPDIR=$P/c/$o EDIT=${2:+${2:A}} STITCHWORT_DUMP_IR="Main.*" STITCHWORT_CLANG=$H/clangcap nice -n 15 ${STITCHWORT:?} build --native --optimize $src -o $P/v/$o > $P/v/$o.ir 2>&1 || { grep -v "│" $P/v/$o.ir | head -40; exit 1 }
