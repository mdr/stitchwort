-- What the table `holds` held after each commit of a round, from the log its
-- trigger keeps and PostgreSQL's own commit times. One row: whether the end
-- is what the table holds now; the commits; the holds given up; and the most
-- rows, seats sold, and seats sold or held at any commit. Held is judged by
-- the latest clock that a booking saved so far had read, which is its hold's
-- `until` less the length: later than that some request may think a hold is
-- over, so this counts too few and never too many.
with commits as (
  select xid, row_number() over (order by pg_xact_commit_timestamp(xid::xid), xid) as n
  from (select distinct xid from log) as each_one
), events as (
  select n, seq, what, id, until from log join commits using (xid)
), clocks as (
  select n, until - :length * interval '1 ms' as read from events where what = 'INSERT' and n > 2
), states as (
  select c.n, r.id, r.until, coalesce((select max(read) from clocks where clocks.n <= c.n), 'infinity') as clock
  from commits c left join lateral (
    select distinct on (id) id, until, what from events where events.n <= c.n order by id, events.n desc, seq desc
  ) r on r.what <> 'DELETE'
), counts as (
  select n, count(id) as rows, count(id) filter (where until is null) as sold,
    count(id) filter (where until is null or until > clock) as taken
  from states group by n
)
select (select rows from counts order by n desc limit 1) = (select count(*) from holds)
    and (select sold from counts order by n desc limit 1) = (select count(*) from holds where until is null),
  (select count(*) - 2 from commits), (select count(*) from log where what = 'DELETE'),
  max(rows), max(sold), max(taken)
from counts;
