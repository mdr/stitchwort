#!/bin/sh
# A C compiler for `build --native` to link with that rewrites the prologues of
# the program's object first (one_sp_update.py).
here=$(dirname "$0")
for a in "$@"; do
  case $a in *program.o) python3 -I "$here/one_sp_update.py" "$a" ;; esac
done
exec cc "$@"
