-- Adds `Route.on` to Routing.Base's type.
namespace Routing.Patterns

import Std (Text)
import Routing.Base (Method, Route)

def Route.on (method: Method) (pattern: Text): Route := { method = method, pattern = pattern }

def root: Text := "/"
