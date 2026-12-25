create table contacts (
  id bigint generated always as identity primary key,
  team bigint not null references teams (id),
  name text not null,
  -- The name in small letters, to sort and search by.
  folded text collate "C" not null,
  email text,
  phone text,
  note text not null,
  made timestamptz not null,
  changed timestamptz not null,
  version bigint not null,
  unique (team, email)
);
create index contacts_by_name on contacts (team, folded, id);
create index contacts_by_change on contacts (team, changed, id);

create table addresses (
  id bigint generated always as identity primary key,
  contact bigint not null references contacts (id),
  label text not null,
  street text not null,
  city text not null,
  postcode text,
  country text not null
);
create index addresses_contact on addresses (contact);
