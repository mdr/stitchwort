-- What the desk was asked to refund. `request` is the number the caller's page made.
create table asks (
  id bigint generated always as identity primary key,
  request text not null unique,
  payment text not null,
  pence bigint not null,
  placed timestamptz not null,
  standing text not null check (standing in ('waiting', 'accepted', 'refused')),
  refund text
);

-- The company's refunds, as the last sync found them.
create table refunds (
  id text primary key,
  payment text not null,
  pence bigint not null,
  customer text,
  status text not null,
  reference text,
  created timestamptz not null
);
