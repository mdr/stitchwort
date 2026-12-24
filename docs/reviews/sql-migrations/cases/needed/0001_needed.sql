create domain needed as numeric not null;
create domain wanted as needed;
create table sales (id bigint primary key, asked needed, paid wanted, given wanted default 0);
