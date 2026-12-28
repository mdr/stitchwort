"""The made-up theorems of `dev/same-accepted --family statements`.

Each states something of a computation moved from one row of abilities to
another while the rest of those rows wasn't known: handlers inside handlers,
with no type written. Such a move is another term than one between rows known
from the start, though both print alike, and where the program that is run isn't
known the two don't convert. So it matters which of them a statement has, a
definition's body, or a theorem that is used.

A program is a shape (which handlers), a way the unknown program stands in it,
and a form (what is stated, of what else, and how it is proved). Only shapes that
set the rule off are here: `State.run 0 (() => Fail.toResult prog)`, two handlers
round a program with those two abilities, does not. The shapes named `law: …` are
of another kind: only a second reading of the statement gets past them.
"""

import re
from collections import namedtuple

HEAD = """import Std (Clock, Effect, Emit, Fail, Http, Instant, List, Nat, Result, Sql, State, Throw)

ability Ask where
  ask: Nat → {Ask} Nat

def Ask.always (n: Nat) (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Ask.ask _, resume => resume n

type Item (e: Effect.Effects) = { run: () → {Fail, Ask | e} Nat }
def item (run: () → {Fail, Ask | e} Nat): Item e := { run }

type Shop = { jobs: List Nat }

type Held (a: Type) (x: a): Prop = | Is
theorem law ∀ [a: Type] (x: a): Held a x := Held.Is
"""

# `outer` runs `<in>`, which is `inner`, of type `type`, run on `<prog>`. `row`
# is the program's, `result` the whole's, and `arms` its patterns.
Shape = namedtuple("Shape", "name row outer inner type result arms given", defaults=("",))

OK = ("Ok _", "Err _")
PAIR = ("(_, _)",)
SHAPES = [
    Shape("throw", "Throw Nat, Fail, State Nat", "Fail.toResult (() => State.run 0 (() => <in>))",
          "Throw.toResult <prog>", "{Fail, State Nat} Result Nat Nat", "Result (Pair Nat (Result Nat Nat)) Text", OK),
    Shape("own", "Ask, Fail, State Nat", "Fail.toResult (() => State.run 0 (() => <in>))",
          "Ask.always 1 <prog>", "{Fail, State Nat} Nat", "Result (Pair Nat Nat) Text", OK),
    Shape("recover", "Fail, State Nat", "State.run 0 (() => Fail.toResult (() => <in>))",
          "Fail.recover (_ => 1) <prog>", "{Fail, State Nat} Nat", "Pair Nat (Result Nat Text)", PAIR),
    Shape("item", "Ask, Fail, State Nat", "State.run 0 (() => Fail.toResult (() => <in>))",
          "Ask.always 1 (() => (item <prog>).run ())", "{Fail, State Nat} Nat", "Pair Nat (Result Nat Text)", PAIR),
    Shape("emit", "Fail, State Nat, Emit Nat", "Emit.toListIn (() => State.run 0 (() => <in>))",
          "Fail.toResult <prog>", "{State Nat, Emit Nat} Result Nat Text",
          "Pair (List Nat) (Pair Nat (Result Nat Text))", PAIR),
    Shape("field", "Fail, State Nat, Emit Nat", "(Emit.toListIn (() => State.run 0 (() => <in>))).snd.fst",
          "Fail.toResult <prog>", "{State Nat, Emit Nat} Result Nat Text", "Nat", ("0", "Succ _")),
    Shape("four", "Ask, Fail, State Nat, Emit Nat", "Emit.toListIn (() => State.run 0 (() => Fail.toResult (() => <in>)))",
          "Ask.always 1 <prog>", "{Fail, State Nat, Emit Nat} Nat", "Pair (List Nat) (Pair Nat (Result Nat Text))", PAIR),
    Shape("clock", "Fail, Clock, State Nat", "Fail.toResult (() => State.run 0 (() => <in>))",
          "Clock.fixed now <prog>", "{Fail, State Nat} Nat", "Result (Pair Nat Nat) Text", OK, "(now: Instant)"),
    Shape("twice", "Fail, State Nat", "Fail.toResult (() => State.run 0 (() => <in>))",
          "State.run 1 <prog>", "{Fail, State Nat} Pair Nat Nat", "Result (Pair Nat (Pair Nat Nat)) Text", OK),
    Shape("client", "Http.Client, Fail, State Nat", "Fail.toResult (() => State.run 0 (() => <in>))",
          "Http.Client.given answers <prog>", "{Fail, State Nat} Nat", "Result (Pair Nat Nat) Text", OK,
          "(answers: Http.Client.Answers)"),
    Shape("sql", "Ask, Throw Nat, Fail, Sql Shop",
          "Sql.keeps rule shop way (() => Fail.toResult (() => Throw.toResult (() => <in>)))",
          "Ask.always 1 <prog>", "{Throw Nat, Fail, Sql Shop} Nat", "Prop", (),
          "(shop: Shop) (way: Sql.Way) (rule: Shop → Prop)"),
]

# How the program is handed to the handlers: by its name, where it has one.
WAYS = {"name": "(() => <call>)", "thunk": "(() => <call>)", "more": "(() => <call> + 1)"}

# What is stated, and its proof. `E` is the computation written out, `W` the
# definition whose body is `E`, `L` the computation with its inner handler in a
# definition, whose row is written, and `R` their type. `Kept` says nothing of its
# argument. `EN`, `WN`, `EL` and `WL` are of a program that runs through the number
# `n` or the list `ns` first. `~` stands for the binders, `ARGS` for their names.
FORMS = {
    # The computation, and nothing else that has it.
    "alone: computing": "theorem t∀~: E = E := byComputing",
    "alone: a helper in the same words": "theorem stated∀~: E = E := byComputing\ntheorem t∀~: E = E := stated ARGS",
    "alone: law _": "theorem t∀~: Kept E := law _",
    "alone: law, its argument given": "theorem t∀~: Kept E := law E",
    "alone: law, its implicit given": "theorem t∀~: Kept E := law [a := R] _",
    "alone: premise": "theorem t∀~ (h: E = v): E = v := h",
    "alone: flipped premise": "theorem t∀~ (h: E = v): v = E := h.flipped",
    "alone: premise under a forall": "theorem t∀~ (h: ∀ (u: Nat) => E = v): ∀ (u: Nat) => E = v := h",
    "alone: rewrite": "theorem t∀~ (h: E = v): Kept E := rewrite h then law v",
    "alone: and": "theorem t∀~ (h: E = v): E = v ∧ Kept E := Both h (law _)",
    "alone: iff": "theorem t∀~: E = v ↔ E = v := { forward = h => h, backward = h => h }",
    "alone: cases": "theorem t∀~: Kept E := match E with | ARMS => law _",
    "alone: cases, named": "theorem t∀~: Kept E := match found: E with | ARMS => law _",
    "alone: let": "theorem t∀~: Kept E :=\n  let whole := E\n  law whole",
    "alone: by the number": "theorem t∀~ (n: Nat): Kept EN := match n with\n  | 0 => law _\n  | Succ k => t ARGS k",
    "alone: by the list": "theorem t∀~ (ns: List Nat): Kept EL := match ns with\n  | [] => law _\n  | [_, ..ks] => t ARGS ks",
    # A definition's body has it too.
    "definition: computing": "theorem t∀~: W = E := byComputing",
    "definition: computing, flipped": "theorem t∀~: E = W := byComputing",
    "definition: law of it": "theorem t∀~: Kept E := law W",
    "definition: from the text": "theorem t∀~ (h: E = v): W = v := h",
    "definition: to the text": "theorem t∀~ (h: W = v): E = v := h",
    "definition: rewrite to the text": "theorem t∀~ (h: W = v): E = v := rewrite h",
    "definition: rewrite from the text": "theorem t∀~ (h: E = v): W = v := rewrite h",
    "definition: cases": "theorem t∀~ (h: W = v): E = v := match W, h with | _, h => h",
    "definition: and": "theorem t∀~: W = E ∧ Kept E := Both byComputing (law _)",
    "definition: iff": "theorem t∀~: W = v ↔ E = v := { forward = h => h, backward = h => h }",
    "definition: under a forall": "theorem t∀~: ∀ (u: Nat) => W = E := _ => byComputing",
    "definition: by the number": "theorem t∀~ (n: Nat): WN = EN := match n with\n  | 0 => byComputing\n  | Succ k => t ARGS k",
    "definition: by the list": "theorem t∀~ (ns: List Nat): WL = EL := match ns with\n  | [] => byComputing\n  | [_, ..ks] => t ARGS ks",
    "definition: in a def's signature": "def t~ (h: E = v): W = v := h",
    "proposition: from it": "def Holds~: Prop := E = v\ntheorem t∀~ (h: Holds ARGS): E = v := h",
    "proposition: to it": "def Holds~: Prop := E = v\ntheorem t∀~ (h: E = v): Holds ARGS := h",
    "record: its field": "type Has~: Prop = { holds: E = v }\ntheorem t∀~ (h: Has ARGS): E = v := h.holds",
    "record: made": "type Has~: Prop = { holds: E = v }\ntheorem t∀~ (h: E = v): Has ARGS := { holds = h }",
    # A theorem that states it is used by one that doesn't.
    "used: law": "theorem stated∀~: Kept E := law _\ntheorem t∀~: Kept W := stated ARGS",
    "used: its premise": "theorem stated∀~ (h: E = v): Kept v := law _\ntheorem t∀~ (h: W = v): Kept v := stated ARGS h",
    "used: rewrite": "theorem stated∀~ (h: E = v): E = v := h\ntheorem t∀~ (h: W = v): Kept W := rewrite stated ARGS h then law v",
    "used: by the number": "theorem stated∀~ (n: Nat): Kept EN := match n with\n  | 0 => law _\n  | Succ k => stated ARGS k\n"
                           "theorem t∀~ (n: Nat): Kept WN := stated ARGS n",
    "used: by the list": "theorem stated∀~ (ns: List Nat): Kept EL := match ns with\n  | [] => law _\n  | [_, ..ks] => stated ARGS ks\n"
                         "theorem t∀~ (ns: List Nat): Kept WL := stated ARGS ns",
    "used: by each other": "theorem stated∀~ (n: Nat): Kept EN := match n with\n  | 0 => law _\n  | Succ k => t ARGS k\n"
                           "theorem t∀~ (n: Nat): Kept WN := match n with\n  | 0 => law _\n  | Succ k => stated ARGS k",
    # A written row is known from the start. Whether either reading is then the
    # same term depends on the shape.
    "written: computing": "theorem t∀~: L = E := byComputing",
    "written: from the text": "theorem t∀~ (h: E = v): L = v := h",
    "written: to the text": "theorem t∀~ (h: L = v): E = v := h",
    "written: rewrite": "theorem t∀~ (h: L = v): E = v := rewrite h",
    "written: used": "theorem stated∀~: Kept E := law _\ntheorem t∀~: Kept L := stated ARGS",
    # Here a definition's body would have to be read again, not the statement.
    "written: a definition": "theorem t∀~: L = W := byComputing",
    "written: and a definition": "theorem t∀~: L = E ∧ W = E := Both byComputing byComputing",
}

LOOPS = """def count (n: Nat) (prog: ROW): ROWOF := match n with
  | 0 => prog ()
  | Succ k => count k prog
def through (ns: List Nat) (prog: ROW): ROWOF := match ns with
  | [] => prog ()
  | [_, ..ks] => through ks prog
"""

# Programs only a second reading of the statement gets past: a law about an
# `Item`'s program in any place, given a row that is open until the law's premise
# is compared, as in `examples/accept/open-row-that-comes-to-nothing.sw`.
LAW_HEAD = HEAD[:HEAD.index("type Item")] + """type Item (e: Effect.Effects) = { run: () → {Throw Nat, Fail | e} Nat }

def item (run: () → {Throw Nat, Fail | e} Nat): Item e := { run }

type Handles (e: Effect.Effects) (item: Item e) (holds: (() → {Throw Nat, Fail | e} Nat) → Prop): Prop =
  | Given (answers: holds (() => item.run ()))

theorem handles ∀ [e: Effect.Effects] [run: () → {Throw Nat, Fail | e} Nat]
    [holds: (() → {Throw Nat, Fail | e} Nat) → Prop] (answers: holds (() => run ())):
    Handles e (item run) holds :=
  Handles.Given answers

theorem law ∀ (item: Item e) (holds: (() → {Throw Nat, Fail | e} Nat) → Prop)
    (each: Handles e item holds):
    holds (() => item.run ()) :=
  match each with | Handles.Given answers => answers

"""

# The ability handled besides the item's own, by what, and the parameter that needs.
LAW_SHAPES = {
    "law: clock": ("Clock", "Clock.fixed now (() => <in>)", "(now: Instant) "),
    "law: own": ("Ask", "Ask.always 1 (() => <in>)", ""),
    "law: state": ("State Nat", "State.eval 0 (() => <in>)", ""),
    "law: client": ("Http.Client", "Http.Client.given answers (() => <in>)", "(answers: Http.Client.Answers) "),
    "law: two": ("Ask, Clock", "Clock.fixed now (() => Ask.always 1 (() => <in>))", "(now: Instant) "),
}

# The abilities that stay.
LAW_WAYS = {"nothing left": "", "State left": ", State Text", "Emit left": ", Emit Text"}

LAW_FORMS = {
    "law: its item given": "theorem t ∀ ~: AFTER := law (item (() => prog ())) PLACE (handles its)",
    "law: its item left out": "theorem t ∀ ~: AFTER := law _ PLACE (handles its)",
    "law: used by another": "theorem stated ∀ ~: AFTER := law (item (() => prog ())) PLACE (handles its)\n"
                            "theorem t ∀ ~: AFTER := stated ARGS",
    # The definition's body would have to be read again.
    "law: used for a definition": "theorem stated ∀ ~: AFTER := law (item (() => prog ())) PLACE (handles its)\n"
                                  "def After ~: Prop := AFTER\ntheorem t ∀ ~: After ARGS := stated ARGS",
}


def law_program(shape, way, form):
    ability, handler, given = LAW_SHAPES[shape]
    left = LAW_WAYS[way]

    def kept(call):
        return f"Kept (() => {handler.replace('<in>', call)})"

    pieces = {
        "AFTER": kept("(item (() => prog ())).run ()"),
        "PLACE": f"(answer => {kept('answer ()')})",
        "ARGS": " ".join([*re.findall(r"\((\w+):", given), "prog", "its"]),
    }
    binders = f"{given}(prog: () → {{Throw Nat, Fail, {ability}{left}}} Nat) (its: {kept('prog ()')})"
    return "\n".join([
        LAW_HEAD + f"type Kept (prog: () → {{Throw Nat, Fail{left}}} Nat): Prop = | Is\n",
        _filled(LAW_FORMS[form].replace("~", binders), pieces),
        "",
    ])


def _filled(text, pieces):
    """`text` with each word that names a piece replaced by it."""
    return re.sub(r"\b(" + "|".join(pieces) + r")\b", lambda word: pieces[word[0]], text)


def program(shape, way, form):
    """The source of one, or None if the shape has no such form."""
    body = FORMS[form]
    if "ARMS" in body and not shape.arms:
        return None
    row = f"() → {{{shape.row}}} Nat"
    given = f" {shape.given}" if shape.given else ""
    names = re.findall(r"\((\w+):", shape.given)
    binders = f"(prog: {row}){given}"

    def run(call):
        """The program handed to the handlers, which calls `call`."""
        if call == "prog ()" and way == "name":
            return "prog"
        return WAYS[way].replace("<call>", call)

    def text(call):
        return shape.outer.replace("<in>", shape.inner.replace("<prog>", run(call)))

    def whole(program):
        return f"({' '.join(['whole', program, *names])})"

    layered = shape.outer.replace("<in>", " ".join(["inner", "prog", *names]))
    valued = "= v" in body or "Kept v" in body
    pieces = {
        "E": f"({text('prog ()')})",
        "EN": f"({text('count n prog')})",
        "EL": f"({text('through ns prog')})",
        "W": whole("prog"),
        "WN": whole("(() => count n prog)"),
        "WL": whole("(() => through ns prog)"),
        "L": f"({layered})",
        "R": f"({shape.result})",
        "Kept": f"Held ({shape.result})",
        "ARMS": " | ".join(shape.arms),
        "ARGS": " ".join(["prog", *names, *["v"] * valued]),
    }
    taken = f" {binders}" + (f" (v: {shape.result})" if valued else "")
    stated = body.replace("∀~", f" ∀{taken}").replace("~", taken)
    return "\n".join([
        HEAD,
        LOOPS.replace("ROWOF", f"{{{shape.row}}} Nat").replace("ROW", row),
        f"def inner {binders}: {shape.type} := {shape.inner.replace('<prog>', run('prog ()'))}",
        f"def whole {binders}: {shape.result} :=\n  {text('prog ()')}\n",
        _filled(stated, pieces),
        "",
    ])


def programs():
    """(name, source) of each: shape / way / form."""
    for shape in SHAPES:
        for way in WAYS:
            for form in FORMS:
                source = program(shape, way, form)
                if source is not None:
                    yield f"{shape.name} / {way} / {form}", source
    for shape in LAW_SHAPES:
        for way in LAW_WAYS:
            for form in LAW_FORMS:
                yield f"{shape} / {way} / {form}", law_program(shape, way, form)
