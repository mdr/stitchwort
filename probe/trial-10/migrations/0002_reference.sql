-- The caller's own name for a booking, so that asking twice books once.
alter table bookings add column reference text unique;
