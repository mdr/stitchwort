create table shows (
  id bigint generated always as identity primary key,
  title text not null,
  starts timestamptz not null,
  most bigint not null check (most > 0)
);

create table seats (
  id bigint generated always as identity primary key,
  show bigint not null references shows (id),
  row text not null,
  number bigint not null,
  unique (show, row, number)
);

create table orders (
  id bigint generated always as identity primary key,
  show bigint not null references shows (id),
  customer text not null,
  made timestamptz not null
);

create table tickets (
  id bigint generated always as identity primary key,
  "order" bigint not null references orders (id),
  seat bigint not null unique references seats (id)
);
