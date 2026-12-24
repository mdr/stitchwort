#!/bin/sh
# Re-runs the probes of docs/proposals/sql-ability.md: check.sh STITCHWORT STD-DIR.
# The service itself is examples/accept/sql-service.sw now, on the library's ability.
# Run it from a scratch folder holding copies of the .sw files: check and test
# write a cache where they run.
set -e
for probe in reader.sw two-databases.sw made-keys.sw; do
  STITCHWORT_JOBS=2 "$1" check --std-dir "$2" "$probe"
  STITCHWORT_JOBS=2 "$1" test --std-dir "$2" "$probe"
done
