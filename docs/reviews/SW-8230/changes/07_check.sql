alter table bookings add constraint short check (ends - starts < 100);
