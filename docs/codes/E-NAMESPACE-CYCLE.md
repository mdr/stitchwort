# E-NAMESPACE-CYCLE: Namespaces that need each other

Namespaces that use each other have no load order, whether they are a project's namespaces or the standard library's files. Move what both need into one of them, or into a third namespace that both use.
