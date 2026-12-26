import Std (Env, Fail, Http, IO, Secret, Throw)
import Std.Http (ApiError, Client, Origin, Path, Request, Response, Route)
import Std.Http.Method (Get)
import Std.Http.OpenApi.Scheme (Basic)
import Std.Http.Problem (Refused)

-- begin staff
def respond (password: Secret) (request: Request): {Throw ApiError, Fail} Response :=
  let staff := (answer: () → {Throw ApiError, Fail} Response) =>
    if request.basic.any (.is (Secret.of "staff") password) then answer ()
    else Throw.throw (Http.notSignedInBasic (realm := "reports"))
  let routes := [
    Route.fixed Get (Path.from "health") (() => Http.ok "up"),
    Route.fixed Get (Path.from "reports") (() => staff (() => Http.ok "12 bikes mended"))
  ]
  let description := Route.fixed Get (Path.from "openapi.json") (() =>
    Http.ok (Http.OpenApi.document "Reports" "1" routes |> Http.OpenApi.securedBy "staff" Basic ["GET /reports"]))
  Http.Routes.respond [..routes, description] request

def main(): {IO, Fail, Partial} () :=
  let password := (Env.real (() => Secret.fromEnv "STAFF_PASSWORD")).orFail "STAFF_PASSWORD isn't set"
  Http.serveWith (respond password)
-- end staff

-- begin tests
test "the reports are for who has the password" :=
  let at := Origin.of "https://reports.example.com"
  let reports := (password: Text) =>
    Client.answeredBy (Http.answer (respond (Secret.of "tandem"))) (() =>
      Client.signedInBasic at (Secret.of "staff") (password := Secret.of password) (() =>
        Client.callFixed Get at (Path.from "reports") Text))
  reports "tandem" == Ok "12 bikes mended"
    ∧ match reports "trike" with
      | Err (Refused response _) =>
        response.headers.get "www-authenticate" == Some "Basic realm=\"reports\", charset=\"UTF-8\""
      | _ => False
-- end tests
