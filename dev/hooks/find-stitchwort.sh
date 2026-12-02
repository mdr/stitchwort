# Sourced by the hook scripts (stitchwort-check): sets $root (this checkout)
# and $bin (a release `stitchwort`, or empty), found as in stitchwort-fmt-check:
# this checkout's, then the main checkout's, then any folder above.
root=$(git rev-parse --show-toplevel)
common=$(git rev-parse --path-format=absolute --git-common-dir)
find_bin() {
  local t=$1/target cand
  for cand in "$t/release/stitchwort" \
    ${CARGO_BUILD_TARGET:+"$t/$CARGO_BUILD_TARGET/release/stitchwort"} \
    "$t"/*/release/stitchwort; do
    if [ -x "$cand" ]; then echo "$cand"; return; fi
  done
}
bin=$(find_bin "$root")
for next in "$(dirname "$common")" "$root"; do
  dir=$next
  while [ -n "$dir" ] && [ -z "$bin" ]; do
    bin=$(find_bin "$dir")
    [ "$dir" = / ] && break
    dir=$(dirname "$dir")
  done
done
