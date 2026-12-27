create table staff (
  id bigint generated always as identity primary key,
  name text not null,
  token_hash text not null unique,
  role text not null check (role in ('desk', 'reader'))
);

create table bookings (
  id bigint generated always as identity primary key,
  customer text not null,
  bike text not null,
  day date not null,
  pence bigint not null,
  state text not null check (state in ('booked', 'cancelled'))
);

-- What each booking's customer owes, and how far taking it has come.
create table deposits (
  booking bigint primary key references bookings (id),
  pence bigint not null,
  source text not null,
  state text not null check (state in ('owed', 'asked', 'paid', 'failed', 'refund_owed', 'refunded', 'void')),
  payment text
);

-- What customers are to be told.
create table notices (
  id bigint generated always as identity primary key,
  booking bigint not null references bookings (id),
  body text not null,
  due timestamptz not null,
  sent boolean not null
);

-- The payment API's events that have been acted on.
create table events (
  id text primary key,
  received timestamptz not null
);
