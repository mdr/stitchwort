# E-MARK: A mark that can't write this type's conversion

`@[json]` on a type writes its `Json.Codec` from the declaration. It can't for an interface, a type with indices, a type with an `auto` parameter or a constructor with an implicit field. The attributes that go with the mark (`json.name`, `json.names`, `json.tag`, `json.text`, `json.digits`) mean nothing on a type without it, so they are refused there instead of being ignored. A style that `json.names` doesn't have is this error too: the five are `"snake_case"`, `"camelCase"`, `"PascalCase"`, `"SCREAMING_SNAKE_CASE"` and `"kebab-case"`.

```sw broken
import Std (Text)

type Parcel = { @[json.name "post_code"] postcode: Text }
```

```sw fixed
import Std (Text)

@[json]
type Parcel = { @[json.name "post_code"] postcode: Text }
```
