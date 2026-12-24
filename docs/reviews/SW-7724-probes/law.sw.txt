import Std (Bytes, Text)

theorem law ∀ (text: Text): text.utf8.toTextLossy = text := Bytes.utf8LossyRoundTrip text
