# Sourced by the hook scripts. `run_limited SECONDS OUTFILE CMD...` runs CMD
# with its output in OUTFILE and returns its status, or 124 after SECONDS
# (killing CMD and its children by pid; nothing else is signalled).
run_limited() {
  local limit=$1 out=$2 pid start now rc
  shift 2
  "$@" >"$out" 2>&1 &
  pid=$!
  start=$SECONDS
  while kill -0 "$pid" 2>/dev/null; do
    now=$SECONDS
    if [ $((now - start)) -ge "$limit" ]; then
      pkill -P "$pid" 2>/dev/null || true
      kill "$pid" 2>/dev/null || true
      wait "$pid" 2>/dev/null || true
      return 124
    fi
    sleep 0.2
  done
  wait "$pid"
}
