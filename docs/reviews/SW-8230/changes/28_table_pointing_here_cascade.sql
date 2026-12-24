create table notes (id bigint primary key, booking bigint references bookings (id) on delete cascade); insert into notes values (1, 1), (2, 2);
