#!/usr/bin/env bash
# The figures of SW-8629: what TLS through rustls adds to the compiler, the
# runtime library and compiled programs. macOS and Linux.
#
#   nix develop -c bash dev/tls-measure/measure.sh OUT
#
# OUT is an empty folder with 8 GB free: the builds, the programs and
# OUT/figures.txt go there. About 5 release builds of the compiler; delete
# OUT afterwards. JOBS sets cargo's jobs (default 4). VARIANTS picks some of
# "base aws ring aws-always ring-always"; CRATES=no skips the crates alone.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd); shift
export CARGO_TARGET_DIR=$out/target CARGO_BUILD_JOBS=${JOBS:-4}
export CARGO_PROFILE_RELEASE_INCREMENTAL=false   # as the flake builds
# No compiler cache: its answers would be timed as builds.
export RUSTC_WRAPPER= KACHE_DISABLED=1
export STITCHWORT_STD_DIR=$root/crates/elab/src/std STITCHWORT_JOBS=2
release=$CARGO_TARGET_DIR${CARGO_BUILD_TARGET:+/$CARGO_BUILD_TARGET}/release
figures=$out/figures.txt; cc=${CC:-cc}
frameworks=; [ "$(uname)" = Darwin ] && frameworks="-framework Security -framework CoreFoundation"
size() { wc -c < "$1" | tr -d ' '; }
say() { printf '%s\n' "$*" | tee -a "$figures"; }
# say_size LABEL FILE STRIP-FLAG: as it is, and stripped.
say_size() { cp "$2" "$out/s"; chmod u+w "$out/s"; strip $3 "$out/s" 2>/dev/null; say "$1 $(size "$2") stripped $(size "$out/s")"; rm -f "$out/s"; }
# timed LABEL COMMAND...: elapsed and processor seconds.
timed() { local label=$1; shift; local t; TIMEFORMAT='%R elapsed %U user %S system'; { time "$@" > "$out/last.log" 2>&1; } 2> "$out/time" || { cat "$out/last.log" >&2; exit 1; }; t=$(tail -1 "$out/time"); say "time $label: $t"; }
cd "$root"
# Downloads come first, so that nothing timed or built after them can need one.
cargo fetch --locked; cargo fetch --locked --manifest-path "$here/Cargo.toml"
say "== $(uname -sm), $(date '+%Y-%m-%d %H:%M'), $(git rev-parse --short HEAD), jobs $CARGO_BUILD_JOBS"

# The crates alone, from clean, and the test program.
for p in $([ "${CRATES:-yes}" = yes ] && echo aws ring); do
  rm -rf "$out/probe-$p"
  timed "crates alone, $p, from clean" env CARGO_TARGET_DIR="$out/probe-$p" cargo build --release --locked --offline --manifest-path "$here/Cargo.toml" --features "$p"
  cp "$out/probe-$p${CARGO_BUILD_TARGET:+/$CARGO_BUILD_TARGET}/release/tls-measure" "$out/tls-measure-$p"
  say_size "test-program $p" "$out/tls-measure-$p" ""
  rm -rf "$out/probe-$p"
done
$cc -c "$here/use_tls.c" -o "$out/use_tls.o"
# A linker that keeps TLS in: what a compiler that knows would ask for.
cat > "$out/cc-tls" <<X
#!/usr/bin/env bash
exec $cc "\$@" "$out/use_tls.o" $frameworks
X
cat > "$out/cc-frameworks" <<X
#!/usr/bin/env bash
exec $cc "\$@" $frameworks
X
chmod +x "$out/cc-tls" "$out/cc-frameworks"

build() { cargo build --release --locked --offline -p stitchwort-cli -p stitchwort-standalone "$@"; }
for v in ${VARIANTS:-base aws ring aws-always ring-always}; do
  case $v in
    base) features=() ;;
    *-always) features=(--features "stitchwort-cli/tls-${v%-always},stitchwort-standalone/tls-${v%-always},stitchwort-standalone/tls-always") ;;
    *) features=(--features "stitchwort-cli/tls-$v,stitchwort-standalone/tls-$v") ;;
  esac
  timed "build $v (first one from clean, the others the runtime on)" build "${features[@]}"
  case $v in base|aws|ring) touch crates/rt/src/host/net.rs; timed "rebuild after a change in crates/rt, $v" build "${features[@]}" ;; esac
  d=$out/$v; mkdir -p "$d"; cp "$release/stitchwort" "$release/libstitchwort_standalone.a" "$d/"
  say_size "stitchwort $v" "$d/stitchwort" "-S"
  say_size "libstitchwort_standalone.a $v" "$d/libstitchwort_standalone.a" "-S"
  for program in hello http; do
    source=$here/hello.sw; if [ $program = http ]; then source=$root/docs/guide/examples/hello-service.sw; fi
    link=$cc; case $v in *-always) link=$out/cc-frameworks ;; esac
    CC=$link "$d/stitchwort" build "$source" -o "$d/$program" > "$d/$program.log" 2>&1 || { cat "$d/$program.log"; say "$program $v: does not build"; continue; }
    say_size "$program $v" "$d/$program" ""
    case $v in aws|ring)
      CC=$out/cc-tls "$d/stitchwort" build "$source" -o "$d/$program-tls" > "$d/$program-tls.log" 2>&1 || { cat "$d/$program-tls.log"; continue; }
      say_size "$program $v, asking for TLS" "$d/$program-tls" "" ;;
    esac
  done
done
say "== done $(date +%H:%M)"
