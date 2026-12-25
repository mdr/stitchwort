create table trips (
  id bigint primary key,
  starts bigint not null,
  ends bigint,
  shift bigint not null,
  extra bigint,
  title text not null,
  state varchar not null,
  began timestamptz not null,
  ended timestamptz,
  constraint in_order check (starts < ends),
  constraint both_null check (extra <> ends),
  constraint "a ""name"" of its own" check (starts between 1 and 100 and shift > -5),
  constraint titled check (title <> '' and title <> 'it''s "$" ${x}\n'),
  constraint times check (began <= ended),
  constraint state_check check (state in ('open', 'it''s, shut')),
  constraint not_read check (length(title) < 80 or starts > 3),
  constraint text_order check (title > 'a')
);
