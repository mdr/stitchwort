import Std (IO, List, Sql, Text)

def main (): {IO} () := match IO.args () with
  | ["nine"] => (Sql.Migrate.catalogueQueries ++ Sql.Verify.queries |> .take 9).forEach (q => IO.print "${q};")
  | _ => IO.print "${Sql.Verify.reaching};"
