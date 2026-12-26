-- What is left to pay of each invoice, kept beside its total so that lists
-- can be sorted by it. Stop every version from before this one first: they
-- take payments without lowering it. The column has no default, so that none
-- of them starts again.
alter table invoices add column "toPay" bigint;
update invoices set "toPay" = total
  - coalesce((select sum(amount) from payments where payments.invoice = invoices.id), 0)
  - coalesce((select sum(amount) from credits where credits.invoice = invoices.id), 0);
alter table invoices alter column "toPay" set not null;
create index invoices_to_pay on invoices ("toPay", id);
create index invoices_day on invoices (day, id);
