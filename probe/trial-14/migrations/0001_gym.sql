create table people (
  id bigint generated always as identity primary key,
  name text not null,
  role text not null check (role in ('member', 'staff')),
  hash text not null unique
);

create table classes (
  id bigint generated always as identity primary key,
  name text not null,
  starts timestamptz not null,
  places bigint not null,
  cents bigint not null
);

create table bookings (
  id bigint generated always as identity primary key,
  class bigint not null references classes (id),
  member bigint not null references people (id),
  held timestamptz not null,
  cents bigint not null,
  standing text not null check (standing in ('held', 'paid', 'released', 'refunding', 'refunded')),
  payment text,
  checkout text,
  said text
);

create index bookings_by_class on bookings (class);
create index bookings_by_member on bookings (member);
create index classes_by_start on classes (starts, id);
