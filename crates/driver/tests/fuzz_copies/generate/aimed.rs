//! Shapes made on purpose, which chance alone makes too seldom: each puts an
//! array where the analysis has to follow it through something.

use super::{Arr, Fun, Maker, Mode, Nat, Node, Param, Scope, Sig, Ty, Var};
use super::{fun, list, node, opt, own_name, pair, text};

/// A small new array.
const SMALL: &str = "(Array.replicate 2 0)";

impl Maker {
    /// An array that comes out of a map or a callback, usually changed; or
    /// an array changed beside a `let` that holds it.
    pub(super) fn aimed(&mut self, ty: &Ty, scope: &mut Scope, d: usize) -> Option<Node> {
        match ty {
            Nat if self.rng.chance(70) => Some(self.changed_and_read(scope, d)),
            Nat => self.held_by_a_let(scope, d),
            Arr => {
                let out = if self.rng.chance(60) {
                    self.out_of_a_map(scope, d)
                } else {
                    self.out_of_a_callback(scope, d)
                };
                Some(if self.rng.chance(65) {
                    node(Arr, "((@).set 0 1)", vec![out])
                } else {
                    out
                })
            }
            _ => None,
        }
    }

    /// An array read through a map and another container.
    fn out_of_a_map(&mut self, scope: &mut Scope, d: usize) -> Node {
        let m = self.fresh("m");
        // What is read out of an array of arrays is a known cause: the same
        // through an option
        // instead, with nothing drawn differently, or the rest of the program
        // would be another one and the cause look like this whatever it is.
        let nested = self.rng.chance(50) && !self.without.items_of_arrays;
        match self.rng.below(5) {
            0 => {
                let format = format!(
                    "(({{ map = Map.fromList [(1, @)], tag = 2 }}: Shelf).map.getOr 1 {SMALL})"
                );
                node(Arr, &format, self.many(&[Arr], scope, d))
            }
            1 if nested => {
                let format = format!(
                    "(match (Map.fromList [(1, [@].toArray)]).get 1 with \
                     | Some {m} => {m}.getOr 0 {SMALL} | None => {SMALL})"
                );
                node(Arr, &format, self.many(&[Arr], scope, d))
            }
            1 => {
                let format = format!(
                    "(match (Map.fromList [(1, Some @)]).get 1 with | Some (Some {m}) => {m} \
                     | other => {SMALL})"
                );
                node(Arr, &format, self.many(&[Arr], scope, d))
            }
            2 => {
                let format = format!(
                    "(match (Map.fromList [(1, @)]).get 1 with | Some (Some {m}) => {m} \
                     | other => {SMALL})"
                );
                node(Arr, &format, self.many(&[opt(Arr)], scope, d))
            }
            3 => {
                let format = format!("(((Map.fromList [(1, @)]).insert 2 @).getOr 1 {SMALL})");
                node(Arr, &format, self.many(&[Arr, Arr], scope, d))
            }
            _ => {
                let format = format!(
                    "(match (Some (Map.fromList [(1, @)])) with | Some {m} => {m}.getOr 1 {SMALL} \
                     | None => {SMALL})"
                );
                node(Arr, &format, self.many(&[Arr], scope, d))
            }
        }
    }

    /// An array only a callback knows, handed back by what calls it.
    fn out_of_a_callback(&mut self, scope: &mut Scope, d: usize) -> Node {
        let back = self.lambda(&[Nat], &Arr, scope, d.min(1));
        match self.rng.below(4) {
            0 => node(Arr, "(give @)", vec![back]),
            1 => node(Arr, "(giveTwo @).fst", vec![back]),
            2 => node(Arr, "(giveTwo @).snd", vec![back]),
            _ => {
                let n = self.rng.below(3);
                node(Arr, &format!("(giveDeep {n} @)"), vec![back])
            }
        }
    }

    /// A `let` that holds an array which is then changed: read for the last
    /// time before the change, or after it.
    fn held_by_a_let(&mut self, scope: &mut Scope, d: usize) -> Option<Node> {
        let held = self.variable(&Arr, scope)?;
        let holder = [Arr, Ty::Box, opt(Arr), list(Arr), pair(Arr, Nat)][self.rng.below(5)].clone();
        let (h, r, m) = (self.fresh("h"), self.fresh("r"), self.fresh("m"));
        let ty = holder.text(&own_name(&self.prefix));
        let (hold, read) = match &holder {
            Ty::Box => (
                "({ arr = @, tag = 1 }: Box)".to_string(),
                format!("{h}.arr.size"),
            ),
            Ty::Opt(_) => (
                "(Some @)".into(),
                format!("(match {h} with | Some {m} => {m}.size | None => 0)"),
            ),
            Ty::List(_) => (
                "[@]".into(),
                format!("(match {h} with | [{m}, ..rest] => {m}.size | [] => 0)"),
            ),
            Ty::Pair(..) => ("(@, 1)".into(), format!("{h}.fst.size")),
            _ => ("@".into(), format!("{h}.size")),
        };
        let mut inner = scope.clone();
        let change = self.function(&[Arr], &Arr, &mut inner, d.min(1));
        let subs = vec![held.clone(), node(Arr, "(callArr @ @)", vec![change, held])];
        let format = if self.rng.chance(50) {
            let n = self.fresh("n");
            format!("(let {h}: {ty} := {hold}; let {n} := {read}; let {r} := @; {n} + {r}.size)")
        } else {
            format!("(let {h}: {ty} := {hold}; let {r} := @; {r}.size + {read})")
        };
        Some(node(Nat, &format, subs))
    }

    /// `array` changed by one of the natives, or by a definition; mostly not
    /// by `other`, the native that changed it before. With what did it.
    fn changed(&mut self, array: Node, other: &str) -> (Node, &'static str) {
        let ways = [
            ("set", "((@).set 0 5)"),
            ("set", "((@).set 1 3)"),
            ("push", "((@).push 1)"),
            ("push", "((@).push 2)"),
            (
                "pop",
                "(match (@).pop with | Some (rest, last) => rest | None => shared)",
            ),
            ("swap", "((@).swap 0 1)"),
            ("setAt", "(setAt 0 @)"),
        ];
        let mut way = *self.rng.pick(&ways);
        while way.0 == other && self.rng.chance(85) {
            way = *self.rng.pick(&ways);
        }
        (node(Arr, way.1, vec![array]), way.0)
    }

    /// An array changed somewhere in a body and read at its end.
    pub(super) fn changed_and_read(&mut self, scope: &mut Scope, d: usize) -> Node {
        if self.rng.chance(65) {
            self.changed_midway(scope, d)
        } else {
            self.changed_by_a_fold(scope)
        }
    }

    /// An array changed by the callback of a fold, as its first parameter or
    /// its second, and read after.
    fn changed_by_a_fold(&mut self, scope: &mut Scope) -> Node {
        let from = self.leaf(&Arr, scope);
        let (x, y) = (self.fresh("x"), self.fresh("y"));
        let (step, _) = self.changed(text(Arr, y.clone()), "");
        let (fold, binders, args) = if self.rng.chance(70) {
            let binders = format!("({x}: Nat) => ({y}: Array Nat)");
            ("foldRight", binders, vec![Nat, Arr])
        } else {
            let binders = format!("({y}: Array Nat) => ({x}: Nat)");
            ("foldLeft", binders, vec![Arr, Nat])
        };
        let step = node(fun(args, Arr), &format!("({binders} => @)"), vec![step]);
        let format = format!("(([0, 1].{fold} @ @).size + @.size)");
        node(Nat, &format, vec![from.clone(), step, from])
    }

    /// A `let` of a new or changed array, by itself or in something; then a
    /// `match` or an `if` in the middle of the body, with a change of it in
    /// an arm; then a use of it. Sometimes all in the callback of a fold.
    fn changed_midway(&mut self, scope: &mut Scope, d: usize) -> Node {
        let own = own_name(&self.prefix);
        let (e, c, m) = (self.fresh("e"), self.fresh("c"), self.fresh("m"));
        // The value the `let` holds an array of.
        // Mostly one `f` was given, whose copies are seen.
        let from = if self.rng.chance(75) {
            self.leaf(&Arr, scope)
        } else {
            self.make(&Arr, scope, d.min(1))
        };
        let (first, by) = match self.rng.below(8) {
            0 => (from, ""),
            1 | 2 => {
                let k = self.rng.below(5);
                let (then, by) = self.changed(from.clone(), "");
                let (or, _) = self.changed(from.clone(), by);
                let format = format!("(if (@).size > {k} then @ else @)");
                (node(Arr, &format, vec![from, then, or]), by)
            }
            _ => self.changed(from, ""),
        };
        let holder = [Arr, Arr, Ty::Box, pair(Arr, Nat)][self.rng.below(4)].clone();
        let (value, read) = match &holder {
            Ty::Box => (
                node(Ty::Box, "({ arr = @, tag = 1 }: Box)", vec![first]),
                format!("{e}.arr"),
            ),
            Ty::Pair(..) => (
                node(holder.clone(), "(@, 1)", vec![first]),
                format!("{e}.fst"),
            ),
            _ => (first, e.clone()),
        };
        // An arm that changes it, and gives the array or only a number.
        let gives = self.rng.chance(40);
        let ty = if gives { Arr } else { Nat };
        let held = text(Arr, read.clone());
        let (mut arm, by) = self.changed(held.clone(), by);
        if self.rng.chance(20) {
            arm = self.changed(arm, by).0;
        }
        let mut inner = scope.clone();
        self.add(&mut inner, &e, &holder);
        let (arm, other) = if gives {
            (arm, self.make(&Arr, &mut inner, d.min(1)))
        } else {
            let other = self.make(&Nat, &mut inner, d.min(1));
            (node(Nat, "(@).size", vec![arm]), other)
        };
        let middle = match self.rng.below(7) {
            5 | 6 => {
                let k = 1 + self.rng.below(3);
                let format = format!("(match (Some {k}) with | Some {m} => @ | None => @)");
                node(ty, &format, vec![arm, other])
            }
            0 => {
                let of = self.make(&opt(Arr), scope, d.min(1));
                let format = format!("(match @ with | Some {m} => @ | None => @)");
                node(ty, &format, vec![of, arm, other])
            }
            1 => {
                let of = self.make(&Nat, scope, d.min(1));
                let format = format!("(match @ with | Zero => @ | Succ {m} => @)");
                node(ty, &format, vec![of, other, arm])
            }
            2 => {
                let of = self.make(&Ty::Box, scope, d.min(1));
                let format = format!("(match (@: Box) with | {{ arr = {m}, tag = other }} => @)");
                node(ty, &format, vec![of, arm])
            }
            3 => {
                let of = self.make(&list(Arr), scope, d.min(1));
                let format = format!("(match @ with | [{m}, ..rest] => @ | [] => @)");
                node(ty, &format, vec![of, arm, other])
            }
            _ => {
                let of = self.condition(scope, d.min(1));
                node(ty, "(if @ then @ else @)", vec![of, arm, other])
            }
        };
        let then = if gives {
            format!("{c}.size + {read}.size")
        } else {
            format!("{c} + {read}.size")
        };
        let ty = holder.text(&own);
        let whole = node(
            Nat,
            &format!("(let {e}: {ty} := @; let {c} := @; {then})"),
            vec![value, middle],
        );
        if self.rng.chance(20) {
            let (s, k) = (self.fresh("s"), self.fresh("k"));
            let format = format!("([0, 1].foldLeft 0 (({s}: Nat) => ({k}: Nat) => {s} + @))");
            return node(Nat, &format, vec![whole]);
        }
        whole
    }

    /// `def g: Array Nat → Nat → Array Nat := Array.push`, and sometimes
    /// another name for `g`.
    pub(super) fn native_by_name(&mut self) {
        let (native, params, ret) = match self.rng.below(5) {
            0 | 1 => ("Array.set", vec![Arr, Nat, Nat], Arr),
            2 | 3 => ("Array.push", vec![Arr, Nat], Arr),
            _ => ("Array.pop", vec![Arr], opt(pair(Arr, Nat))),
        };
        let own = own_name(&self.prefix);
        let ty = Fun(params.clone(), std::rc::Rc::new(ret.clone()));
        let mut of = native.to_string();
        for _ in 0..1 + self.rng.below(2) {
            let name = self.def_name();
            let body = if self.without.named_functions {
                let names: Vec<String> = (0..params.len()).map(|i| format!("q{i}")).collect();
                let binders: String = (names.iter().zip(&params))
                    .map(|(n, t)| format!("({n}: {}) => ", t.text(&own)))
                    .collect();
                format!("({binders}{of} {})", names.join(" "))
            } else {
                of
            };
            self.define(&name, &[], &ty, false, text(ty.clone(), body));
            of = name;
        }
        let all: Vec<Param> = (params.into_iter())
            .map(|ty| Param {
                name: self.fresh("a"),
                ty,
                mode: Mode::Any,
            })
            .collect();
        self.sig(&of, &all, &ret, false);
    }

    /// A group that counts down and hands on a callback and two or three
    /// arrays, turned round, so that what is known of one parameter takes a
    /// round of the group for each to reach the next. The callback may grow
    /// at each step, so that it is never the same one again.
    pub(super) fn callback_group(&mut self) {
        let long = [1, 2, 2, 3][self.rng.below(4)];
        let callback = fun(vec![Arr], Arr);
        let mut params = vec![Param {
            name: self.fresh("f"),
            ty: callback.clone(),
            mode: Mode::Any,
        }];
        for _ in 0..2 + self.rng.below(2) {
            params.push(Param {
                name: self.fresh("a"),
                ty: Arr,
                mode: Mode::Any,
            });
        }
        let ret = if self.rng.chance(60) { Arr } else { Nat };
        let names: Vec<String> = (0..long).map(|_| self.def_name()).collect();
        let f = params[0].name.clone();
        let arrays: Vec<String> = params[1..].iter().map(|p| p.name.clone()).collect();
        let mut all = vec![Param {
            name: "k".into(),
            ty: Nat,
            mode: Mode::Any,
        }];
        all.extend(params.iter().cloned());
        for i in 0..long {
            let array = |name: &String| text(Arr, name.clone());
            // Which array the callback is given at the end, and which is
            // read after it.
            let (on, by) = (self.rng.below(arrays.len()), self.rng.below(arrays.len()));
            let called = node(Arr, &format!("({f} @)"), vec![array(&arrays[on])]);
            let base = if ret == Arr {
                called
            } else {
                node(Nat, "(@.size + @.size)", vec![called, array(&arrays[by])])
            };
            let handed = match self.rng.below(4) {
                0 | 1 => text(callback.clone(), f.clone()),
                2 => {
                    let x = self.fresh("x");
                    let body = text(Arr, format!("({f} ({f} {x}))"));
                    node(
                        callback.clone(),
                        &format!("(({x}: Array Nat) => @)"),
                        vec![body],
                    )
                }
                _ => {
                    let x = self.fresh("x");
                    let body = node(
                        Arr,
                        &format!("(({f} {x}).push @.size)"),
                        vec![array(&arrays[by])],
                    );
                    node(
                        callback.clone(),
                        &format!("(({x}: Array Nat) => @)"),
                        vec![body],
                    )
                }
            };
            let mut subs = vec![handed];
            let turn = self.rng.below(arrays.len());
            for j in 0..arrays.len() {
                let a = array(&arrays[(j + turn) % arrays.len()]);
                subs.push(if self.rng.chance(15) {
                    node(Arr, &format!("({f} @)"), vec![a])
                } else {
                    a
                });
            }
            let next = &names[(i + 1) % long];
            let step = format!("({next} j{})", " @".repeat(subs.len()));
            let step = node(ret.clone(), &step, subs);
            // The callback applied to what the group gives back.
            let step = if ret == Arr && self.rng.chance(25) {
                node(Arr, &format!("({f} @)"), vec![step])
            } else {
                step
            };
            let body = node(
                ret.clone(),
                "match k with\n    | Zero => @\n    | Succ j => @",
                vec![base, step],
            );
            self.define(&names[i], &all, &ret, false, body);
        }
        all[0].mode = Mode::Fuel(5);
        self.sig(&names[0], &all, &ret, false);
    }
}

/// The prelude's functions that give what their callback gives.
pub(super) fn callback_sigs() -> Vec<Sig> {
    let any = |name: &str, ty: Ty| Param {
        name: name.into(),
        ty,
        mode: Mode::Any,
    };
    let sig = |name: &str, params: Vec<Param>, ret: Ty| Sig {
        name: name.into(),
        params,
        ret,
        fails: false,
        calls: usize::MAX,
        bumps: false,
    };
    let back = || any("f", fun(vec![Nat], Var));
    let mut deep = vec![any("n", Nat), back()];
    deep[0].mode = Mode::Fuel(3);
    vec![
        sig("give", vec![back()], Var),
        sig("giveTwo", vec![back()], pair(Var, Var)),
        sig("giveDeep", deep, Var),
        sig(
            "pass",
            vec![any("f", fun(vec![Arr], Var)), any("x", Arr)],
            Var,
        ),
    ]
}
