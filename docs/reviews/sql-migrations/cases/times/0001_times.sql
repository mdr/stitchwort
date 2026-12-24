create table races (
  id bigint primary key,
  day date not null,
  began timestamptz,
  ended timestamptz(3),
  posted timestamp
);
