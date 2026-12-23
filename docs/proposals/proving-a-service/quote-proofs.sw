-- What the quote service's owner wants to be true. `check.sh` checks this
-- fragment at the end of examples/accept/json-quote-service.sw, which is
-- not changed.

--| Every parcel the courier takes (up to 30 kg) gets a price, and the price
--| is £5 and a penny a gram: the service never answers "too heavy to price"
--| for one.
theorem QuoteRequest.pricedUpToCourierLimit ∀ (request: QuoteRequest)
    (light: request.grams.value ≤ 30000):
    request.price.map (quote => quote.pence.value) = Some (500 + request.grams.value) :=
  rewrite SafeNat.ofNat.eq.ifTrue (500 + request.grams.value) arithmetic

--| A heavier parcel never costs less.
theorem QuoteRequest.heavierNeverCheaper ∀ (lighter heavier: QuoteRequest) (cheap dear: Quote)
    (order: lighter.grams.value ≤ heavier.grams.value)
    (first: lighter.price = Some cheap)
    (second: heavier.price = Some dear):
    cheap.pence.value ≤ dear.pence.value :=
  if fits: 500 + heavier.grams.value ≤ 9007199254740991 then
    let first := rewrite SafeNat.ofNat.eq.ifTrue (500 + lighter.grams.value) arithmetic at first then first
    let second := rewrite SafeNat.ofNat.eq.ifTrue (500 + heavier.grams.value) fits at second then second
    cases
  else
    let second := rewrite SafeNat.ofNat.eq.ifFalse (500 + heavier.grams.value) fits at second then second
    cases
