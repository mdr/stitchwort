create table people (
  id bigint generated always as identity primary key,
  name text not null,
  -- The SHA-256 of the person's token, in hex. The token itself is never kept.
  token text not null unique
);

create table teams (
  id bigint generated always as identity primary key,
  name text not null
);

create table members (
  id bigint generated always as identity primary key,
  team bigint not null references teams (id),
  person bigint not null references people (id),
  role text not null check (role in ('owner', 'editor', 'reader')),
  unique (team, person)
);
create index members_person on members (person);
