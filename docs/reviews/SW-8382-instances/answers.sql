-- What PostgreSQL answers to the statements the programs beside this print,
-- on the rows their theorems are about. Values are bound with no type, as the
-- library sends them (`\bind`). Run: psql -X -f answers.sql, on an empty database.
\set VERBOSITY terse
\pset footer off
\echo ranked: the model says 1, then 2, 1
create table alarms (id bigint primary key, severity text not null);
insert into alarms values (1, 'high'), (2, 'low');
select "id", "severity" from "alarms" where "severity" >= $1 \bind medium \g
select "id", "severity" from "alarms" order by "severity";
\echo ranked-borrowed: the model says 1
create table dives (id bigint primary key, depth bigint not null);
insert into dives values (1, -30), (2, -5);
select "id", "depth" from "dives" where "depth" >= $1 \bind -10 \g
\echo ranked-null: the model says 2, 1
create table jobs (id bigint primary key, due bigint);
insert into jobs values (1, 3), (2, null);
select "id", "due" from "jobs" order by "due";
\echo worded: the model says 2, 1
create table guests (id bigint primary key, name text not null);
insert into guests values (1, 'Zoe'), (2, 'ann');
select "id", "name" from "guests" order by "name" collate "C";
\echo numeric: the model says 300; extremal: 180
create table tasks (id bigint primary key, took bigint not null, minutes bigint not null);
insert into tasks values (1, 2, 2), (2, 3, 3);
select cast(coalesce(sum("took"), 0) as bigint) from "tasks";
select max("took") from "tasks";
\echo ord: the model says 3
select min("minutes") from "tasks";
\echo dated: the model says 1
create table orders (id bigint primary key, placed timestamptz not null);
insert into orders values (1, '1970-01-01 23:30:00+00');
select "id", "placed" from "orders" where ("placed" at time zone 'UTC')::date = $1 \bind 1970-01-02 \g
\echo stored-fits: the model says 1
create table seats (id bigint primary key, ticket bigint not null);
insert into seats values (1, 1000);
select "id", "ticket" from "seats" where "ticket" <> "ticket";
\echo stored-kind: the model says no row, and that a second insert is saved
create table items (id bigint primary key, code bigint not null unique);
insert into items values (1, 7);
select "id", "code" from "items" where "code" = $1 \bind 007 \g
insert into items values ($1, $2) \bind 2 007 \g
\echo stored-read: the model says 1
create table boxes (id bigint primary key, size bigint not null);
insert into boxes values (1, 12);
select "id", "size" from "boxes" where "size" = $1 \bind 10 \g
\echo group-key: the model says (1, 3)
create table sales (id bigint primary key, room bigint not null, day bigint not null);
insert into sales values (1, 7, 3);
select "id", count(*), "day" from "sales" group by "id", "day";
