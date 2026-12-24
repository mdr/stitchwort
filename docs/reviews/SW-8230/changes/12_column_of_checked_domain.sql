create domain grade as text check (value is not null); alter table bookings add column mark grade default 'a';
