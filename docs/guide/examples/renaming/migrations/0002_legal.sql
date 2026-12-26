-- Beside programs that don't know the column, which leave it out.
alter table customers add column legal text not null default '';
