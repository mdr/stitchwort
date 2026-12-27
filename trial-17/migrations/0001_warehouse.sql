create table products (
  id bigint generated always as identity primary key,
  name text not null unique
);

create table shelves (
  id bigint generated always as identity primary key,
  name text not null unique
);

create table stock (
  id bigint generated always as identity primary key,
  shelf bigint not null references shelves (id),
  product bigint not null references products (id),
  pieces bigint not null constraint pieces_not_negative check (pieces >= 0),
  unique (shelf, product)
);

create table receipts (
  id bigint generated always as identity primary key,
  product bigint not null references products (id),
  pieces bigint not null
);

create table dispatches (
  id bigint generated always as identity primary key,
  "order" text not null,
  product bigint not null references products (id),
  pieces bigint not null
);
