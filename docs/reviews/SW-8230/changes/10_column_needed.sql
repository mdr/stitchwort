alter table bookings add column who text; update bookings set who = ''; alter table bookings alter column who set not null;
