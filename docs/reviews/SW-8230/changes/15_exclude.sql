alter table bookings add constraint no_overlap exclude using gist (int8range(starts, ends) with &&);
