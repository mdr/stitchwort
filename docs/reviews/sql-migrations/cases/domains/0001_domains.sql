create domain price as numeric default 0;
create domain cost as price;
create table sales (id bigint primary key, asked price not null, paid cost not null);
