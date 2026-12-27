-- From now on a room is left empty for a quarter of an hour round each
-- booking. Those made before were promised no such time, and stay.
alter table bookings add column cleaned boolean not null default false;

-- No default: a copy of the old service, which doesn't keep the new rule,
-- must not start beside this.
alter table bookings alter column cleaned drop default;
