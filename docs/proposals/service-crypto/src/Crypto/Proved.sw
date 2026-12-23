-- A test vector as a theorem: the kernel computes the digest itself.
namespace Crypto.Proved

import Crypto.Sha256 (hex, sha256, utf8)

theorem sha256OfAbc: hex (sha256 (utf8 "abc")) = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" :=
  byComputing
