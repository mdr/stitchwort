namespace Mistakes

import Std (List)
import Routing.Patterns (..)

def routes: List Routing.Base.Route := [Route.on Routing.Base.Method.Get root]
