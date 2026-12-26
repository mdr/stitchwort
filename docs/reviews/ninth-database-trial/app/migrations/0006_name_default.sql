-- The version of 0004 may still run, and can't read a null `name`: so those
-- after it, which leave the column out, get an empty text there.
update customers set name = "legalName" where name is null;
alter table customers alter column name set default '';
alter table customers alter column name set not null;
