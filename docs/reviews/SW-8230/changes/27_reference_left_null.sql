create table people (id bigint primary key); alter table bookings add column owner bigint references people (id);
