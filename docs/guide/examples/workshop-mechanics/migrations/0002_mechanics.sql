create table mechanics (
  id bigint generated always as identity primary key,
  name text not null unique
);

alter table jobs add column mechanic bigint references mechanics (id);
alter table jobs add column taken timestamptz;
