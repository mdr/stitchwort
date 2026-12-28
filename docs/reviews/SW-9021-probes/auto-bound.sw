namespace Probe

import Std (Nat)

def maxRetries: Nat := 3

def retries (n: Nat): Nat := if n ≤ 3 then n else 3

-- A misspelt constant in a plain value position is refused: E-UNKNOWN-NAME.
theorem retriesBounded ∀ (n: Nat): retries n ≤ maxRetrys := ?
