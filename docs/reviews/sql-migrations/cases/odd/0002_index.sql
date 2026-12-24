-- PostgreSQL won't build an index concurrently inside a transaction, so
-- this statement is alone in its file.
create index concurrently pets_name on pets (name);
