create table staff (
  id bigint generated always as identity primary key,
  name text not null,
  "tokenHash" text not null unique
);

create table bikes (
  id bigint primary key,
  name text not null
);

create table hires (
  id bigint generated always as identity primary key,
  bike bigint not null references bikes (id),
  customer text not null,
  phone text not null,
  starts date not null,
  ends date not null,
  standing text not null check (standing in ('open', 'returned')),
  constraint ends_not_before_start check (starts <= ends)
);

create index hires_by_bike on hires (bike, starts);

create table reminders (
  hire bigint primary key references hires (id),
  phone text not null,
  message text not null,
  until date not null,
  tried timestamptz,
  standing text not null check (standing in ('waiting', 'accepted', 'refused', 'unsure'))
);
