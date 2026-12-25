create table bookings (id bigint primary key, starts bigint not null, ends bigint not null, who text, check (starts < ends)) partition by range (id);
create table bookings_low partition of bookings for values from (0) to (5);
create table bookings_high partition of bookings for values from (5) to (10) partition by range (id);
create table bookings_high_a partition of bookings_high for values from (5) to (7);
create table bookings_high_b partition of bookings_high for values from (7) to (10);
create table notes (id bigint primary key, booking bigint references bookings (id));
