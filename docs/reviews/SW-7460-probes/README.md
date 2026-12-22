# Probes for SW-7460

What [SW-7460-clang-spike.md](../SW-7460-clang-spike.md) was measured with;
§10 there has the commands.

- `bench.py`: builds the benchmark programs each way and times them.
- `table.py`: prints the report's tables from its results.
- `one_sp_update.py`: rewrites Cranelift's arm64 prologues in an object file.
  `one-sp-cc.sh` does that as the C compiler that `build --native` links with.
- `check_sp.py`: checks a rewrite on a symbolic machine.
