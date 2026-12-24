create table notes (id bigint primary key, booking bigint references bookings (id)); insert into notes values (1, 1);
