-- expect-error: E-INSTANCE-NONE
-- The codec by hand needs one for `Plain`, which isn't marked. `Glove`'s,
-- which waits for this codec, has nothing to do with it and isn't named.
import Std (Json, SafeNat)

type Plain = { n: SafeNat }

type Hand = { plain: Plain }

instance Hand.json: Json.Codec Hand :=
  let raw: Std.Described Plain := Json.Codec.described
  {
    described = { raw |
      toData = (hand: Hand) => raw.toData hand.plain,
      fromData = data => (raw.fromData data).map (plain => ({ plain }: Hand))
    }
  }

@[json]
type Glove = { hand: Hand }
