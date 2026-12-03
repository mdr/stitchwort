type Loop = new Loop
def spin: Loop → Void
  | Loop inner => spin inner
