#!/usr/bin/env bash
# Tries a tls-measure program against servers on this machine, and with
# "public" against two public pages made for tests, one connection each:
#   nix develop -c bash dev/tls-measure/try.sh PROGRAM [public]
# On Linux it also tries a certificate signed by an authority it is told of
# through SSL_CERT_FILE, with the right name and a wrong one.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); program=$1; tmp=$(mktemp -d)
trap 'kill $server ${server2:-} 2>/dev/null; rm -rf "$tmp"' EXIT
openssl req -x509 -newkey rsa:2048 -nodes -days 2 -subj /CN=localhost -addext subjectAltName=DNS:localhost -keyout "$tmp/key" -out "$tmp/cert" 2>/dev/null
python3 -I "$here/servers.py" "$tmp/cert" "$tmp/key" > "$tmp/ports" 2> "$tmp/log" & server=$!
until [ -s "$tmp/ports" ]; do sleep 0.1; done
read -r unsigned silent trickle gone < "$tmp/ports"
expect() { local want=$1 label=$2; shift 2; echo "-- $label"; "$@"; local got=$?; if [ $got = "$want" ]; then echo "   as expected"; else echo "   WRONG: exit $got"; fi; }
expect 1 "nobody signed it" "$program" 127.0.0.1 "$unsigned" localhost 5000 get
expect 1 "silent server, limit 1 s" "$program" 127.0.0.1 "$silent" localhost 1000
expect 1 "a byte at a time, limit 1 s" "$program" 127.0.0.1 "$trickle" localhost 1000
expect 1 "hangs up at once" "$program" 127.0.0.1 "$gone" localhost 1000
if [ "$(uname)" = Linux ]; then
  openssl req -x509 -newkey rsa:2048 -nodes -days 2 -subj /CN=test-ca -keyout "$tmp/ca.key" -out "$tmp/ca" 2>/dev/null
  openssl req -newkey rsa:2048 -nodes -subj /CN=localhost -keyout "$tmp/key2" -out "$tmp/req" 2>/dev/null
  openssl x509 -req -in "$tmp/req" -CA "$tmp/ca" -CAkey "$tmp/ca.key" -days 2 -extfile <(printf 'subjectAltName=DNS:localhost\nbasicConstraints=CA:FALSE') -out "$tmp/cert2" 2>/dev/null
  python3 -I "$here/servers.py" "$tmp/cert2" "$tmp/key2" > "$tmp/ports2" 2>> "$tmp/log" & server2=$!
  until [ -s "$tmp/ports2" ]; do sleep 0.1; done
  read -r signed _ < "$tmp/ports2"
  expect 0 "signed, right name" env SSL_CERT_FILE="$tmp/ca" "$program" 127.0.0.1 "$signed" localhost 5000 get
  expect 1 "signed, wrong name" env SSL_CERT_FILE="$tmp/ca" "$program" 127.0.0.1 "$signed" other.test 5000 get
  expect 1 "a machine without certificates" env SSL_CERT_FILE=/nonexistent SSL_CERT_DIR=/nonexistent "$program" 127.0.0.1 "$signed" localhost 5000 get
fi
if [ "${2:-}" = public ]; then
  expect 0 "a public page" "$program" example.com 443 example.com 10000 get
  expect 1 "a public page made for tests, wrong name" "$program" wrong.host.badssl.com 443 wrong.host.badssl.com 10000
fi
echo "-- what the servers saw"; cat "$tmp/log"
