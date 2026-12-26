# E-MARK-NAME-CLASH: Two names of a marked type that are written the same

In the JSON of a type marked `@[json]`, each field of a constructor has its own key and each constructor its own tag: the Stitchwort name, that name in the style `@[json.names "…"]` gives the type (`sentBy` and `sent_by` are both `sent_by` in `"snake_case"`), or the one `@[json.name "…"]` gives. (In a type without fields the tag is the whole value.) Two fields with one key, two constructors with one tag, or a field whose key is the tag's key (`tag`, or the one `@[json.tag "…"]` gives) couldn't be told apart by a reader.

```sw broken
import Std (Text)

@[json]
type Parcel = { postcode: Text, @[json.name "postcode"] town: Text }
```

```sw fixed
import Std (Text)

@[json]
type Parcel = { postcode: Text, @[json.name "post_town"] town: Text }
```
