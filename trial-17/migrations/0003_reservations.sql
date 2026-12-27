-- Goods on a shelf set aside for an order. One that is a day old no longer
-- counts; it is deleted by the next request that needs to know what is free.
create table reservations (
  id bigint generated always as identity primary key,
  "order" text not null,
  shelf bigint not null references shelves (id),
  product bigint not null references products (id),
  pieces bigint not null,
  made timestamptz not null,
  unique ("order", shelf, product)
);
create index on reservations (shelf, product);
create index on reservations (made);
