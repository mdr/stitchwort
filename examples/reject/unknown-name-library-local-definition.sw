-- expect-error: E-UNKNOWN-NAME
-- The library's `Http.Test.overBytes` has a local definition `go`. Using
-- `overBytes` loads its file, and the unknown `go` below still isn't
-- answered with "the library has `Http.Test.overBytes.go`": a local
-- definition is nothing an import brings, and a note mustn't depend on
-- which files happen to be loaded.
import Std (Bytes, Http)

def echo (bytes: Bytes): Bytes := Http.Test.overBytes (_request => Http.Response.failed) bytes

def count: Nat := go
