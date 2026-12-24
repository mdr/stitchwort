alter table bookings add column hours smallint generated always as (ends - starts) stored;
