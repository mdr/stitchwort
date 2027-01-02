"""The lowest priority for a tool's heavy work, whatever it was started with."""

import os

LOWEST = 19


def lowest():
    """Gives this process, and what it starts, the lowest priority, unless it
    has that already. macOS counts to 20, where a `nice -n 19` inside another
    `nice` ends up, and refuses `os.nice` there, `os.nice(0)` too: it would
    come back to 19, which only root may do."""
    if os.getpriority(os.PRIO_PROCESS, 0) < LOWEST:
        os.nice(LOWEST)
