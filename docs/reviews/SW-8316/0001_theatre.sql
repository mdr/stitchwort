create table shows (
  id bigint generated always as identity primary key,
  title text not null,
  starts timestamptz not null,
  seats bigint not null check (seats > 0)
);

create table holds (
  id bigint generated always as identity primary key,
  show bigint not null references shows (id),
  customer text not null,
  seats bigint not null check (seats > 0),
  until timestamptz
);

create table payments (
  id bigint generated always as identity primary key,
  hold bigint not null unique references holds (id),
  pence bigint not null,
  paid timestamptz not null
);
