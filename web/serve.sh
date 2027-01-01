#!/usr/bin/env bash
# Builds the WebAssembly bundle and serves web/ on this machine only:
#   ./web/serve.sh             build, then serve on port 8000
#   ./web/serve.sh --no-build  serve what's already built
#   PORT=9000 ./web/serve.sh   (PORT=0: any free port)
# Run inside `nix develop`, which provides the build tools.
set -euo pipefail
cd "$(dirname "$0")"
if [ "${1:-}" != "--no-build" ]; then
  ./build.sh
fi
# serve.mjs prints the addresses once it is listening.
exec node serve.mjs "${PORT:-8000}"
