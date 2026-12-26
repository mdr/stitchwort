-- Once every program that runs leaves `name` over.
alter table customers drop column name;
alter table customers alter column legal drop default;
