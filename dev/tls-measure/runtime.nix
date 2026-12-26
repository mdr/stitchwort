# The runtime library with TLS, built as the flake builds it (its toolchain,
# its standard environment, crates vendored before the build):
#   nix build --impure --no-link --print-out-paths --file dev/tls-measure/runtime.nix
let
  flake = builtins.getFlake (toString ../..);
in
flake.packages.${builtins.currentSystem}.stitchwort-bin.overrideAttrs (old: {
  pname = "stitchwort-standalone-tls";
  cargoArtifacts = null;
  buildPhase =
    builtins.replaceStrings
      [ "-p stitchwort-cli -p stitchwort-standalone" ]
      [ "-p stitchwort-standalone --features stitchwort-standalone/tls-aws" ]
      old.buildPhase;
  postInstall = "";
})
