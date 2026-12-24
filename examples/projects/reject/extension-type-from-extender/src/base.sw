-- The types.
namespace Routing.Base

import Std (Text)

type Method = | Get | Post

type Route = { method: Method, pattern: Text }
