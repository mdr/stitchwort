-- expect-error: E-UNKNOWN-NAME
namespace Probe

def main(): {IO} () :=
  let arr := Array.replicate 5 0
  IO.print "arr = ${arr.toList}"
