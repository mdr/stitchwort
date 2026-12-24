-- The parcel service's first tables.
create table couriers (
  id bigint primary key,
  name text not null
);

create table parcels (
  id bigint primary key,
  tracking text not null unique,
  owner text not null,
  grams bigint not null check (grams > 0),
  courier bigint references couriers (id),
  delivered boolean not null
);

create table events (
  id bigint primary key,
  parcel bigint not null references parcels (id),
  kind text not null
);
