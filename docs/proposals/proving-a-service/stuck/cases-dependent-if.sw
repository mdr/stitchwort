-- `cases` on a goal stuck on a function written with `if h: … then` (here
-- `SafeNat.ofNat`): two errors that don't say what to do (finding 3 of
-- ../../proving-a-service.md). The proofs that work are in
-- ../quote-proofs.sw.
namespace Probe

import Std (Option, SafeNat)

type QuoteRequest = { grams: SafeNat }

type Quote = { pence: SafeNat }

def QuoteRequest.price (request: QuoteRequest): Option Quote :=
  (SafeNat.ofNat (500 + request.grams.value)).map (pence => { pence })

-- E-MATCH-MOTIVE, "the kernel's reason: type mismatch"
theorem priced ∀ (request: QuoteRequest)
    (light: request.grams.value ≤ 30000):
    request.price.map (quote => quote.pence.value) = Some (500 + request.grams.value) :=
  cases

-- E-TYPE-MISMATCH: expected `True = True`, but this has type `… ≤ 9007199254740491`
theorem heavierNeverCheaper ∀ (lighter heavier: QuoteRequest) (cheap dear: Quote)
    (order: lighter.grams.value ≤ heavier.grams.value)
    (first: lighter.price = Some cheap)
    (second: heavier.price = Some dear):
    cheap.pence.value ≤ dear.pence.value :=
  cases
