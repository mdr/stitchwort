-- expect-error: E-UNKNOWN-FIELD
-- `Http.Routes` is an alias of a list, and its functions are found on a plain
-- list only where the alias itself is imported. The message says what to
-- import.
import Std (Http)
import Std.Http (Path, Route)
import Std.Http.Method (Get)

test "a pretend server in a test" :=
  let routes := [Route.fixed Get (Path.from "reports") (() => Http.ok "all well")]
  (routes.answer (Http.Test.get "/reports")).status.code == 200
