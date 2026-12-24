create table jobs (
  id bigint generated always as identity primary key,
  bike text not null,
  owner text not null,
  done boolean not null
);

create table charges (
  job bigint primary key references jobs (id),
  pence bigint not null
);
