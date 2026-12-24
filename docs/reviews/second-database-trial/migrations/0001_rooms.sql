create table rooms (
  id bigint generated always as identity primary key,
  name text not null unique,
  seats bigint not null
);

create table people (
  id bigint generated always as identity primary key,
  email text not null unique
);

create table bookings (
  id bigint generated always as identity primary key,
  room bigint not null references rooms (id),
  person bigint not null references people (id),
  starts timestamptz not null,
  ends timestamptz not null,
  note text,
  made timestamptz not null,
  check (starts < ends)
);
