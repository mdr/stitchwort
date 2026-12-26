create table credits (
  id bigint generated always as identity primary key,
  invoice bigint not null references invoices (id),
  amount bigint not null,
  reason text not null,
  day date not null,
  constraint credit_is_something check (amount > 0)
);

create index credits_invoice on credits (invoice);
