create table staff (
  id bigint generated always as identity primary key,
  name text not null,
  role text not null check (role in ('admin', 'editor', 'reader')),
  "tokenHash" text not null unique
);

create table customers (
  id bigint generated always as identity primary key,
  name text not null,
  email text not null unique,
  country text not null,
  "termDays" bigint not null,
  constraint term_is_short check ("termDays" <= 365)
);

create table invoices (
  id bigint generated always as identity primary key,
  customer bigint not null references customers (id),
  state text not null check (state in ('draft', 'sent', 'paid', 'void')),
  day date not null,
  due date,
  note text,
  reference text,
  total bigint not null,
  overdue boolean not null,
  year bigint,
  number bigint,
  unique (year, number)
);

create table lines (
  id bigint generated always as identity primary key,
  invoice bigint not null references invoices (id),
  position bigint not null,
  description text not null,
  thousandths bigint not null,
  price bigint not null,
  rate text not null check (rate in ('standard', 'reduced', 'zero')),
  net bigint not null,
  vat bigint not null,
  unique (invoice, position)
);

create table payments (
  id bigint generated always as identity primary key,
  invoice bigint not null references invoices (id),
  reference text not null unique,
  amount bigint not null,
  day date not null,
  constraint amount_is_something check (amount > 0)
);

create index invoices_customer on invoices (customer);
create index payments_invoice on payments (invoice);
