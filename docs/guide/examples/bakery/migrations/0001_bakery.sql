create table orders (
  id bigint generated always as identity primary key,
  cake text not null,
  card text not null,
  pence bigint not null,
  placed timestamptz not null,
  standing text not null check (standing in ('waiting', 'paid', 'declined', 'unsure')),
  payment text
);
