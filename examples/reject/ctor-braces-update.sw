-- expect-error: E-CANNOT-INFER
-- Braces after `Meeting` name its fields and can't update an event. Without
-- `Meeting` they update `minutes`, which every event has, but not `title`.
type Event =
  | Meeting { title: Text, minutes: Nat }
  | Break { minutes: Nat }

def longer (event: Event): Event := Meeting { event | minutes = 40 }

def renamed (event: Event): Event := Meeting { event | title = "Review" }

def right (event: Event): Event := { event | minutes = 40 }
