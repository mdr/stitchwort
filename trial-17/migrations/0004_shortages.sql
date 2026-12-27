-- A product may have a lowest amount. The products there are have none (0),
-- so none of them is short until somebody sets one.
alter table products add column least bigint not null default 0;
alter table products alter column least drop default;

-- A time during which a product was under its lowest amount, and what became of
-- telling the supplier. The number is the key that the supplier knows it by, so
-- a row is never deleted.
create table shortages (
  id bigint generated always as identity primary key,
  product bigint not null references products (id),
  pieces bigint not null,
  since timestamptz not null,
  standing text not null check (standing in ('waiting', 'told', 'refused', 'unsure')),
  "over" boolean not null
);
create index on shortages (product);
