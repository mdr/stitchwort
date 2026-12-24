-- Things a schema file's data can't say: each is written there as a
-- comment and reported, never dropped.
create table owners (
  id integer primary key,
  name varchar(40) not null,
  balance numeric(10, 2) not null,
  email text
);

create unique index owners_email on owners (lower(email));

create table pets (
  id bigint primary key,
  owner bigint not null references owners (id) on delete cascade,
  name text not null,
  note text default 'a; b' -- a semicolon in a quoted text, and one in a comment; neither ends the statement
);

create function touch() returns trigger language plpgsql as $body$
begin
  new.name := trim(new.name);
  return new;
end;
$body$;

create trigger pets_touch before insert on pets for each row execute function touch();

create view named_pets as select name from pets;
