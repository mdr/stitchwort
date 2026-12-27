create table rooms (
  id bigint generated always as identity primary key,
  name text not null unique,
  seats bigint not null
);

create table bookings (
  id bigint generated always as identity primary key,
  room bigint not null references rooms (id),
  person bigint not null,
  starts timestamptz not null,
  ends timestamptz not null,
  people bigint not null,
  constraint sensible_length check
    (ends >= starts + interval '15 minutes' and ends <= starts + interval '8 hours')
);

create index bookings_by_room on bookings (room, starts);
create index bookings_by_person on bookings (person, starts);
