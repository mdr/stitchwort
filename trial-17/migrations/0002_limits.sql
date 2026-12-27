-- The most pieces a shelf holds, of all products together. The shelves that
-- are there take 100, or what they hold now if that is more; from now on a new
-- shelf says how many.
alter table shelves add column most bigint not null default 100;
update shelves set most = greatest(100, (select coalesce(sum(pieces), 0) from stock where stock.shelf = shelves.id));
alter table shelves alter column most drop default;
