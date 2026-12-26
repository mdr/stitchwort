-- Once every program that runs writes both columns. From now on `name` may
-- be left out: '' is a text, which the programs that still read it can read.
update customers set legal = name where legal <> name;
alter table customers alter column name set default '';
