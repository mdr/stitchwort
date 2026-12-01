# L-ALLOW-UNUSED: An `@[allow]` that allows nothing

A hint: a declaration carries `@[allow "name"]` for a lint that doesn't fire on it, so the attribute hides nothing and would hide a real finding if one appeared later. Two names never get this: `allow-unused` itself, and `theorem-binders`, which is found from the file's text after the checker is done and allows itself. Remove the attribute.
