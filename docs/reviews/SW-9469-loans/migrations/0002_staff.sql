-- Members of staff may have ten loans at a time.
alter table members add column staff boolean not null default false;
alter table members alter column staff drop default;
