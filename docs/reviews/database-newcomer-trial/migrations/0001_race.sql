create table clubs (
  id bigint generated always as identity primary key,
  name text not null unique
);

create table runners (
  id bigint generated always as identity primary key,
  bib bigint not null unique,
  name text not null,
  club bigint references clubs (id),
  withdrawn boolean not null
);

create table finishes (
  runner bigint primary key references runners (id),
  seconds bigint not null,
  crossed timestamptz not null default now()
);
