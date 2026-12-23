--| Meant to be refused: the likeliest mistakes with a date today.
namespace Mistakes.Date

import Std (Text)
import Today.Date (Date)

-- 1. A month that doesn't exist.
def month: Date := Date.of "2026-13-01"

-- 2. The 29th of February in a year without one.
def leap: Date := Date.of "2026-02-29"

-- 3. A date from text that arrives at run time.
def later (text: Text): Date := Date.of text

-- 4. A text where a date is wanted.
def plain: Date := "2026-12-23"
