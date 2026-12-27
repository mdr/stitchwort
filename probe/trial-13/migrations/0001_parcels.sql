create table parcels (
  id bigint primary key,
  number text not null,
  shipment text not null,
  reference text,
  status text not null,
  message text not null,
  updated timestamptz not null
);
create index parcels_by_number on parcels (number);
create index parcels_by_updated on parcels (updated, id);

create table notes (
  id bigint generated always as identity primary key,
  parcel bigint not null references parcels (id),
  body text not null,
  written timestamptz not null
);
create index notes_by_parcel on notes (parcel);

create table syncs (
  id bigint primary key,
  started timestamptz not null
);
