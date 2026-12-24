create table a (id bigint primary key);
create table b (id bigint primary key, a bigint references a (id) deferrable initially deferred);
insert into b (id, a) values (1, 9);
