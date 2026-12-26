-- A customer gets a legal name and maybe a trading name. `name` stays while
-- versions of the service that know only it are running: they leave
-- "legalName" null, and the versions after them write both.
alter table customers add column "legalName" text;
alter table customers add column "tradingName" text;
update customers set "legalName" = name;
