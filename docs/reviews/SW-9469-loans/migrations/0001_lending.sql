create table members (
  id bigint generated always as identity primary key,
  name text not null
);

create table books (
  id bigint generated always as identity primary key,
  isbn text not null unique,
  title text not null,
  authors text not null
);

create table copies (
  id bigint generated always as identity primary key,
  book bigint not null references books (id)
);

-- A loan stays when the copy comes back: `returned` is null while it is out.
-- `request` is the caller's own key for the loan, so that one sent twice is one loan.
create table loans (
  id bigint generated always as identity primary key,
  request text not null unique,
  copy bigint not null references copies (id),
  member bigint not null references members (id),
  due date not null,
  renewals bigint not null,
  returned date
);

-- `copy` is null while the member waits, and the copy that is kept for them after that.
create table reservations (
  id bigint generated always as identity primary key,
  book bigint not null references books (id),
  member bigint not null references members (id),
  copy bigint references copies (id),
  unique (book, member)
);

create index loans_by_member on loans (member);
create index loans_by_copy on loans (copy);
