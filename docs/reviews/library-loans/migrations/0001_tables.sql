-- The village library: its books, its readers, and who has had what.
create table books (
  id bigint primary key,
  title text not null
);

create table readers (
  id bigint primary key,
  name text not null
);

create table loans (
  id bigint primary key,
  book bigint not null references books (id),
  reader bigint not null references readers (id),
  lent bigint not null,
  due bigint not null,
  returned bigint
);
