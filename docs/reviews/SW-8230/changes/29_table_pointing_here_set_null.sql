create table notes (id bigint primary key, booking bigint references bookings (id) on delete set null); insert into notes values (1, 1), (2, 2);
