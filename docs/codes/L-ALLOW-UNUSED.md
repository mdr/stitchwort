# L-ALLOW-UNUSED: An `@[allow]` that allows nothing

A hint: a declaration carries `@[allow "name"]` for a lint that doesn't fire on it, so the attribute hides nothing and would hide a real finding if one appeared later. Two names never get this: `allow-unused` itself, and `theorem-binders`, which is found from the file's text after the checker is done and allows itself. Remove the attribute.

An allow for `sum-by` or `product-by` on a definition only spec code uses is unused too: those hints stay quiet there, so the allow silences nothing. Spec-only is judged by uses in the definition's own namespace, so a use from another namespace isn't seen.

```sw broken
import Std (Nat)

@[allow "shadow"]
def twice (n: Nat): Nat := n + n
```

```sw fixed
import Std (Nat)

def twice (n: Nat): Nat := n + n
```
