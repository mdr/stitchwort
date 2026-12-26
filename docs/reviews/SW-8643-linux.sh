#!/usr/bin/env bash
# The tests of Net.sendWatching, and of what a failed send leaves to be
# received, on Linux: run from the repo's root on a Linux machine, on the
# commit to test. All on 127.0.0.1; a few minutes, nearly all of it building.
set -euo pipefail
[ "$(uname)" = Linux ] || { echo "this is for Linux"; exit 1; }
nix develop -c cargo test --release -p stitchwort-rt --lib -- \
  a_send_that_watches what_had_arrived_is_received_after_a_failed_send
nix develop -c cargo test --release -p stitchwort-cli --test running -- \
  an_answer_before_the_whole_request
