-- The texts of checks here are what `pg_get_constraintdef` gave on
-- PostgreSQL 18.6 and 17.11, alike, for the check in the comment above each
-- (docs/reviews/SW-8441/forms.sh). `role` is a `text` column and `code` a
-- `varchar(9)`.

test "Sql.Schema.wordsOf: the words of a check that only lists them, in each way the database shows one" :=
  let role := [
    "CHECK ((role = ANY (ARRAY['owner'::text, 'reader'::text])))",
    -- role in ('owner')
    "CHECK ((role = 'owner'::text))",
    -- role in ('it''s', 'reader')
    "CHECK ((role = ANY (ARRAY['it''s'::text, 'reader'::text])))",
    -- role in ('two words', 'a, b')
    "CHECK ((role = ANY (ARRAY['two words'::text, 'a, b'::text])))",
    -- role in ('x''::text, ''y', 'c')
    "CHECK ((role = ANY (ARRAY['x''::text, ''y'::text, 'c'::text])))",
    -- role in ('back\\slash', '', 'b"c')
    "CHECK ((role = ANY (ARRAY['back\\slash'::text, ''::text, 'b\"c'::text])))"
  ]
  let code := [
    -- code in ('owner', 'editor')
    "CHECK (((code)::text = ANY ((ARRAY['owner'::character varying, 'editor'::character varying])::text[])))",
    -- The same after the table was restored from a dump: that text, made a check again.
    "CHECK (((code)::text = ANY (ARRAY[('owner'::character varying)::text, ('it''s'::character varying)::text])))",
    -- code = any (array['owner', 'editor'])
    "CHECK (((code)::text = ANY (ARRAY['owner'::text, 'editor'::text])))",
    -- code in ('owner'::text, 'editor'::text)
    "CHECK (((code)::text = ANY ((ARRAY[('owner'::text)::character varying, ('editor'::text)::character varying])::text[])))",
    -- code in ('it''s')
    "CHECK (((code)::text = 'it''s'::text))"
  ]
  role.map (Sql.Schema.wordsOf "role")
    == [
      Some ["owner", "reader"],
      Some ["owner"],
      Some ["it's", "reader"],
      Some ["two words", "a, b"],
      Some ["x'::text, 'y", "c"],
      Some ["back\\slash", "", "b\"c"]
    ]
    ∧ code.map (Sql.Schema.wordsOf "code")
      == [
        Some ["owner", "editor"],
        Some ["owner", "it's"],
        Some ["owner", "editor"],
        Some ["owner", "editor"],
        Some ["it's"]
      ]
    ∧ Sql.Schema.wordsOf "Odd Name" "CHECK ((\"Odd Name\" = ANY (ARRAY['a'::text, 'b'::text])))" == Some ["a", "b"]
    ∧ Sql.Schema.wordsOf "code" "CHECK ((role = 'owner'::text))" == None

test "Sql.Schema.wordsOf: a check that does anything else lists no words" :=
  [ -- role in ('owner', null): no value breaks it.
    "CHECK ((role = ANY (ARRAY['owner'::text, NULL::text])))",
    "CHECK (((role IS NULL) OR (role = 'owner'::text)))",
    "CHECK (((role IS NOT NULL) AND (role = ANY (ARRAY['owner'::text, 'b'::text]))))",
    "CHECK ((role <> ALL (ARRAY['a'::text, 'b'::text])))",
    "CHECK ((role <> 'a'::text))",
    "CHECK (((role COLLATE \"C\") = ANY (ARRAY['a'::text, 'b'::text])))",
    "CHECK (((role = 'a'::text) AND (role = ANY (ARRAY['b'::text, 'c'::text]))))",
    "CHECK ((role = ANY ('{owner,reader}'::text[])))",
    "CHECK ((role = CURRENT_USER))",
    "CHECK ((role = 'owner'::text)) NO INHERIT",
    "CHECK ((role = 'owner'::text)",
    ""
  ].all
    (check => Sql.Schema.wordsOf "role" check == None)
