-- Once no version from before 0004 runs: rows they added get their legal
-- name, and `name` may be left out by versions that no longer write it.
update customers set "legalName" = name where "legalName" is null;
alter table customers alter column "legalName" set not null;
alter table customers alter column name drop not null;
