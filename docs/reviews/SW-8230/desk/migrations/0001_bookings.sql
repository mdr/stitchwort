create table bookings (
  id bigint primary key,
  starts bigint not null,
  ends bigint not null,
  constraint ends_after_start check (starts < ends)
);
