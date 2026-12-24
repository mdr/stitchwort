create function quiet() returns trigger language plpgsql as 'begin return null; end'; create trigger quiet before insert on bookings for each row execute function quiet();
