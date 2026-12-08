-- expect-error: E-DATA-AUTO
-- An interface's `auto` parameter is found by instance search wherever the
-- interface is written, so it must ask for an interface
-- (docs/proposals/multi-parameter-interfaces.md R2).

interface Scaled (d k: Type) [auto same: k = k] = { scale: k → d → d }
