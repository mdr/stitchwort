# Sourced by the scripts beside it: a server on $port with a database
# `desk`, and the service on $web. Stops only what it started.
initdb -D "$work/data" -A trust -U desk -E UTF8 --locale=C > /dev/null || exit 1
pg_ctl start -w -D "$work/data" -l "$work/server.log" \
  -o "-c listen_addresses=127.0.0.1 -c port=$port -c unix_socket_directories=" > /dev/null || exit 1
createdb -h 127.0.0.1 -p "$port" -U desk desk
sql() { psql -h 127.0.0.1 -p "$port" -U desk -X -q -A -t "$@"; }
migrate() { "$stitchwort" run --std-dir "$std" "$work/desk/migrate.sw" -- "$@" 2>&1 | sed "s|$work/||g"; }
# serve [DATABASE]: false when the service stopped instead of listening.
serve() {
  : > "$work/out"; : > "$work/err"
  (cd "$work/desk" && exec "$stitchwort" run --std-dir "$std" Desk.Main.main -- "$port" "${1:-desk}" "$web") >> "$work/out" 2>> "$work/err" &
  service=$!
  until grep -q listening "$work/out" "$work/err"; do
    case "$(ps -o stat= -p $service)" in ''|Z*) false ;; esac || { echo "the service stopped:"; sed 's/^/  /' "$work/err"; return 1; }
    sleep 0.2
  done
  echo "the service listens; on standard error:"; sed 's/^/  /' "$work/err"
}
unserve() { kill $service; wait $service 2> /dev/null; }
ask() { echo "$1 /$2 ${3:-} -> $(curl -s -w " %{http_code}" -X "$1" "127.0.0.1:$web/$2" ${3:+-d "$3"})"; }
