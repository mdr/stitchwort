namespace Mistakes

import Std (List)
import Routing.Base (Get, Route)
import Routing.Patterns (Route, root)

def routes: List Route := [Route.on Get root]
