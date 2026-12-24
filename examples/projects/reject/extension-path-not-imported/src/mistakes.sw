namespace Mistakes

import Std (List)
import Routing.Base (Get, Route)
import Routing.Patterns (root)

def routes: List Route := [Route.on Get root]
