//! Named arguments (docs/proposals/named-arguments.md §4): `f (x := e)` for
//! an explicit parameter, `f [x := e]` for an implicit or `auto` one, in any
//! order and mixed with positional arguments.
//!
//! A call's arguments are matched to the parameters of its head's signature
//! (§4.3, D1115), filling slots in written order (§4.2 rule 1, D1112): a
//! positional argument takes the first explicit parameter still free, a
//! named one the parameter it names. The result is the list of arguments in
//! parameter order, which the rest of the elaborator applies as it does a
//! positional call: so a pure named call is the same term as the positional
//! one (§4.2 rule 6). An explicit parameter left free before the last one
//! given makes the call a function of it (§4.2 rule 3, D1095), whose
//! parameter is a variable, never an unknown (§4.2 rule 5).

use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::check::quote_or_written;
use stitchwort_core::value::{Head, force};
use stitchwort_core::{Icit, Name, Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::Expr;

use crate::check::{Arg, Ctx, Piped, Result};
use crate::defaults::HeadDefaults;

/// One parameter of a signature: its name and kind.
#[derive(Clone, Debug)]
pub(crate) struct Param {
    pub name: Name,
    pub icit: Icit,
    /// The type of the parameter, where the signature was read from a
    /// function type (for the language server's hover over a name).
    pub ty: Option<Value>,
    /// It has a default value: given by name only, and filled with its
    /// default by a call that doesn't name it
    /// (docs/proposals/signature-defaults.md §6).
    pub default: bool,
}

/// The parameters a call may name (§4.3).
#[derive(Clone, Debug)]
pub(crate) struct Signature {
    pub params: Vec<Param>,
    /// The walk stopped at an unknown: the names of what follows (if
    /// anything) would come from unification, so they aren't known here.
    pub open: bool,
    /// The walk stopped at a type that may still compute once the
    /// parameters have values (`Picker n`, with `n` a parameter): the names
    /// of what follows are found after applying the arguments ([`split`]).
    pub stuck: bool,
    /// The head's parameter defaults, from its declaration.
    pub defaults: Option<HeadDefaults>,
}

impl Signature {
    /// The signature with the head's parameter defaults.
    pub(crate) fn with_defaults(mut self, defaults: HeadDefaults) -> Signature {
        for (param, has) in self.params.iter_mut().zip(&defaults.defaulted) {
            param.default = *has;
        }
        self.defaults = Some(defaults);
        self
    }

    /// Whether nothing at all is known: the head's type is an unknown.
    fn unknown(&self) -> bool {
        self.params.is_empty() && self.open
    }
}

/// The signature of a function of type `ty`: its parameters, through
/// computation types (the stages of a curried effectful function), until
/// something that isn't a function type. A type synonym or a type computed
/// by a definition is unfolded; an unknown, even a solved one, ends the
/// walk, since its names would depend on unification order (D1115).
pub(crate) fn signature(cx: &Ctx, ty: &Value) -> Result<Signature> {
    let g = cx.g();
    let mut level = cx.level();
    let mut ty = ty.clone();
    let mut params = Vec::new();
    loop {
        if let Value::Neutral(Head::Meta(_), _) = ty {
            return Ok(Signature {
                params,
                open: true,
                stuck: false,
                defaults: None,
            });
        }
        if let Some((_, value)) = crate::effects::comp_parts_at(cx, level, &ty)? {
            ty = value;
            continue;
        }
        match force(&g, ty.clone())? {
            Value::Pi(x, icit, dom, cod, binder) => {
                params.push(Param {
                    name: x,
                    icit,
                    ty: Some((*dom).clone()),
                    default: false,
                });
                ty = cod.open(&g, level, binder)?;
                level += 1;
            }
            Value::Neutral(Head::Meta(_), _) => {
                return Ok(Signature {
                    params,
                    open: true,
                    stuck: false,
                    defaults: None,
                });
            }
            other => {
                return Ok(Signature {
                    params,
                    open: false,
                    stuck: matches!(other, Value::Neutral(Head::Def(_), _)),
                    defaults: None,
                });
            }
        }
    }
}

/// The signature of a list of fields or parameters written in a
/// declaration (a constructor's fields, a data type's parameters).
pub(crate) fn declared(params: impl IntoIterator<Item = (Name, Icit)>) -> Signature {
    Signature {
        params: params
            .into_iter()
            .map(|(name, icit)| Param {
                name,
                icit,
                ty: None,
                default: false,
            })
            .collect(),
        open: false,
        stuck: false,
        defaults: None,
    }
}

/// Whether any of `args` is named.
pub(crate) fn any(args: &[Arg]) -> bool {
    args.iter()
        .any(|a| matches!(a, Arg::Named(..) | Arg::NamedExplicit(..)))
}

/// One parameter's place in a call, in parameter order.
#[derive(Clone)]
pub(crate) enum Slot<'a> {
    /// An argument: positional (`Arg::Explicit`, `Arg::Piped`) for an
    /// explicit parameter, `Arg::Named` for an implicit one.
    Given(Arg<'a>),
    /// An explicit parameter no argument gives, before the last one given:
    /// the call is a function of it.
    Missing(Name),
    /// The parameter dot notation's receiver fills.
    Receiver,
}

/// What fills a parameter while matching.
#[derive(Clone, Copy)]
enum Fill<'a> {
    Arg(Arg<'a>),
    Receiver,
}

/// Matches `args`, in written order, to the parameters of `sig` (§4.2 rule
/// 1): a dot receiver fills the explicit parameter `receiver` (its index
/// among the explicit parameters) first; then a positional argument fills
/// the first explicit parameter still free, and a named one the parameter
/// it names. Positional arguments past the end of the signature follow in
/// order. The result is in parameter order, up to the last parameter given:
/// implicit parameters not named are left out (they're inserted as
/// unknowns, as in a positional call), explicit ones are
/// [`Slot::Missing`].
///
/// With the head's defaults ([`Signature::defaults`]), a positional
/// argument skips a defaulted parameter, and each defaulted parameter not
/// named is given its default, `Arg::Default`, counting as given
/// (docs/proposals/signature-defaults.md §6.1).
pub(crate) fn plan<'a>(
    cx: &Ctx,
    sig: &Signature,
    args: &[Arg<'a>],
    receiver: Option<usize>,
) -> Result<Vec<Slot<'a>>> {
    Ok(plan_indexed(cx, sig, args, receiver)?
        .into_iter()
        .map(|(_, slot)| slot)
        .collect())
}

/// [`plan`], with the index of the parameter each slot is for (`None` for
/// a positional argument past the end).
pub(crate) fn plan_indexed<'a>(
    cx: &Ctx,
    sig: &Signature,
    args: &[Arg<'a>],
    receiver: Option<usize>,
) -> Result<Vec<(Option<usize>, Slot<'a>)>> {
    let params = &sig.params;
    let (filled, overflow) = fill(cx, sig, args, receiver, false)?;
    let defaulted: Vec<usize> = (0..params.len())
        .filter(|&i| params[i].default && filled[i].is_none())
        .collect();
    if let Some(defaults) = &sig.defaults
        && let Some(&left_out) = defaulted.first()
    {
        let past = (filled.iter().enumerate().skip(defaults.header))
            .find_map(|(_, f)| match f {
                Some(Fill::Arg(arg @ (Arg::Explicit(_) | Arg::Piped(_)))) => Some(*arg),
                _ => None,
            })
            .or_else(|| overflow.first().copied());
        if let Some(arg) = past {
            return Err(past_the_end(
                defaults,
                &params[left_out].name,
                arg,
                receiver.is_some(),
                has_piped(cx, args),
            ));
        }
    }
    let last = filled
        .iter()
        .rposition(Option::is_some)
        .max(defaulted.last().copied());
    let mut slots = Vec::new();
    if let Some(last) = last {
        for (i, fill) in filled.iter().enumerate().take(last + 1) {
            match fill {
                Some(Fill::Arg(arg)) => slots.push((Some(i), Slot::Given(placed(*arg)))),
                Some(Fill::Receiver) => slots.push((Some(i), Slot::Receiver)),
                None if params[i].default => {
                    let defaults = sig.defaults.as_ref().expect("only with defaults");
                    slots.push((Some(i), Slot::Given(Arg::Default(defaults.arg(i)))))
                }
                None if params[i].icit == Icit::Explicit => {
                    slots.push((Some(i), Slot::Missing(params[i].name.clone())))
                }
                None => {}
            }
        }
    }
    slots.extend(overflow.into_iter().map(|arg| (None, Slot::Given(arg))));
    Ok(slots)
}

/// Whether a positional argument of `args` comes after all of the header's
/// parameters in a call that leaves a default out, with the receiver of a dot
/// call as the first argument: [`plan`] refuses it ([`past_the_end`]).
pub(crate) fn goes_past_the_end(cx: &Ctx, sig: &Signature, args: &[Arg]) -> bool {
    let Some(defaults) = &sig.defaults else {
        return false;
    };
    let Ok((filled, overflow)) = fill(cx, sig, args, Some(0), false) else {
        return false;
    };
    let left_out = (sig.params.iter().zip(&filled)).any(|(p, f)| p.default && f.is_none());
    let past = (filled.iter().skip(defaults.header))
        .any(|f| matches!(f, Some(Fill::Arg(Arg::Explicit(_) | Arg::Piped(_)))));
    left_out && (past || !overflow.is_empty())
}

/// `E-DEFAULT-POSITIONAL` (docs/proposals/signature-defaults.md §6.3): the
/// positional argument `arg` comes after all of the header's parameters,
/// in a call that leaves out `left_out`, which has a default.
/// Called by a dot (`dotted`), it is to be called by its name: `(x.f) a` is
/// `x.f a`. With a value `piped` in, brackets alone don't help: `x |> (f a)`
/// is `f x a`, as `x |> f a` is.
fn past_the_end(
    defaults: &HeadDefaults,
    left_out: &Name,
    arg: Arg,
    dotted: bool,
    piped: bool,
) -> Diagnostic {
    let f = &defaults.name;
    let apply = match (piped, dotted) {
        (true, _) => format!(
            "`|>` makes the value before it the first argument of the call, in brackets or not: \
             to apply the call's result to that value, write it after the brackets: `({f} …) …`"
        ),
        (false, true) => format!(
            "to apply the result of the call to this argument, put the call in brackets, by the \
             function's name: `({f} …) …`"
        ),
        (false, false) => format!(
            "to apply the result of the call to this argument, put the call in brackets: \
             `({f} …) …`"
        ),
    };
    Diagnostic::error(
        "E-DEFAULT-POSITIONAL",
        format!(
            "this argument comes after all of `{f}`'s parameters, but `{left_out}` was left out \
             and has a default"
        ),
    )
    .with_label(arg_span(&arg), "after the last parameter")
    .with_note(format!(
        "a parameter with a default is given by name only: to give `{left_out}`, write \
         `({left_out} := …)`"
    ))
    .with_note(apply)
}

/// Whether the first of `args` is a value piped into the call, for a message.
/// A literal piped in is an argument as any other (`pipe.rs`): only a piped
/// one is written before the call's head, where the call's span starts.
fn has_piped(cx: &Ctx, args: &[Arg]) -> bool {
    match args.first() {
        Some(Arg::Piped(piped)) => matches!(piped.origin, crate::check::PipeOrigin::Pipe),
        Some(Arg::Explicit(e)) => e.span().start <= cx.span.start,
        _ => false,
    }
}

/// What [`plan`] matches each parameter of `sig` with (`Arg::Explicit` for
/// an explicit one, `Arg::Named` for an implicit one), and the positional
/// arguments past the end: for a constructor, whose fields are elaborated
/// by their own code.
pub(crate) fn assign<'a>(
    cx: &Ctx,
    sig: &Signature,
    args: &[Arg<'a>],
) -> Result<(Vec<Option<Arg<'a>>>, Vec<Arg<'a>>)> {
    let (filled, overflow) = fill(cx, sig, args, None, false)?;
    let assigned = (filled.into_iter())
        .map(|f| match f {
            Some(Fill::Arg(arg)) => Some(placed(arg)),
            _ => None,
        })
        .collect();
    Ok((assigned, overflow))
}

/// Splits a call whose signature is [`Signature::stuck`] and that names a
/// parameter the signature doesn't show: `pick 1 (count := 2)`, with
/// `pick (n: Nat): Picker n`, where `count` is a parameter of what `Picker 1`
/// computes to. The arguments are matched as [`plan`] matches them, those
/// naming something the signature lacks set aside with the positional
/// arguments past its end; if that fills every explicit parameter, the
/// result is the arguments for the signature, in parameter order, and the
/// rest in written order, to be matched against the type of the call
/// applied to the first: `(pick 1) (count := 2)`, which means the same, a
/// call meaning the same however it's bracketed (§4.2 rule 1). The names
/// after the stuck type are then read from what it computes to (§4.3,
/// "Synonyms and reduction"). `None` if the call isn't such a call.
pub(crate) fn split<'a>(
    cx: &Ctx,
    sig: &Signature,
    args: &[Arg<'a>],
) -> Result<Option<(Vec<Arg<'a>>, Vec<Arg<'a>>)>> {
    if !sig.stuck || !any(args) || sig.defaults.is_some() {
        return Ok(None);
    }
    let unknown_name = |arg: &Arg| match arg {
        Arg::Named(name, _) | Arg::NamedExplicit(name, _) => {
            !sig.params.iter().any(|p| *p.name == *name.text)
        }
        _ => false,
    };
    if !args.iter().any(unknown_name) {
        return Ok(None);
    }
    let (filled, rest) = fill(cx, sig, args, None, true)?;
    let mut first = Vec::new();
    for (param, fill) in sig.params.iter().zip(filled) {
        match fill {
            Some(Fill::Arg(arg)) => first.push(placed(arg)),
            None if param.icit == Icit::Explicit => return Ok(None),
            _ => {}
        }
    }
    // Applying nothing wouldn't change the type.
    if first.is_empty() {
        return Ok(None);
    }
    Ok(Some((first, rest)))
}

/// The matching of [`plan`]: what fills each parameter, and the positional
/// arguments past the end of the signature. With `lenient`, a named
/// argument the signature has no parameter for goes with those (in written
/// order) rather than being an error, for [`split`].
fn fill<'a>(
    cx: &Ctx,
    sig: &Signature,
    args: &[Arg<'a>],
    receiver: Option<usize>,
    lenient: bool,
) -> Result<(Vec<Option<Fill<'a>>>, Vec<Arg<'a>>)> {
    let params = &sig.params;
    let mut filled: Vec<Option<Fill<'a>>> = vec![None; params.len()];
    let explicit: Vec<usize> = (0..params.len())
        .filter(|&i| params[i].icit == Icit::Explicit)
        .collect();
    if let Some(k) = receiver
        && let Some(&i) = explicit.get(k)
    {
        filled[i] = Some(Fill::Receiver);
    }
    let mut overflow: Vec<Arg<'a>> = Vec::new();
    // Whether a positional argument has gone past the end.
    let mut spilled = false;
    for arg in args {
        match arg {
            Arg::Explicit(_) | Arg::Piped(_) | Arg::Default(_) => {
                match explicit
                    .iter()
                    .find(|&&i| filled[i].is_none() && !params[i].default)
                {
                    Some(&i) if !spilled => filled[i] = Some(Fill::Arg(*arg)),
                    _ => {
                        spilled = true;
                        overflow.push(*arg)
                    }
                }
            }
            Arg::Named(name, _) | Arg::NamedExplicit(name, _)
                if lenient && !sig.params.iter().any(|p| *p.name == *name.text) =>
            {
                overflow.push(*arg)
            }
            Arg::Named(name, _) | Arg::NamedExplicit(name, _) => {
                let wants_explicit = matches!(arg, Arg::NamedExplicit(..));
                let i = find(cx, sig, name, wants_explicit)?;
                if let Some(ty) = &params[i].ty {
                    let mut names = cx.names.clone();
                    names.extend(params[..i].iter().map(|p| p.name.clone()));
                    cx.e.note_parameter(name, ty, names);
                }
                if let Some(earlier) = filled[i] {
                    return Err(duplicate(name, earlier));
                }
                filled[i] = Some(Fill::Arg(*arg));
            }
        }
    }
    Ok((filled, overflow))
}

/// The arguments of `slots` as a positional call's, if no parameter is
/// missing and there's no receiver.
pub(crate) fn positional<'a>(slots: &[Slot<'a>]) -> Option<Vec<Arg<'a>>> {
    slots
        .iter()
        .map(|s| match s {
            Slot::Given(arg) => Some(*arg),
            Slot::Missing(_) | Slot::Receiver => None,
        })
        .collect()
}

/// The index of the parameter `name` names, with the bracket written.
fn find(
    cx: &Ctx,
    sig: &Signature,
    name: &stitchwort_syntax::ast::Name,
    explicit: bool,
) -> Result<usize> {
    let params = &sig.params;
    let matching: Vec<usize> = (0..params.len())
        .filter(|&i| *params[i].name == *name.text)
        .collect();
    let right_kind: Vec<usize> = matching
        .iter()
        .copied()
        .filter(|&i| (params[i].icit == Icit::Explicit) == explicit)
        .collect();
    match right_kind[..] {
        [i] => Ok(i),
        [] if !matching.is_empty() => Err(wrong_bracket(name, explicit)),
        [] => Err(unknown(cx, sig, name)),
        _ => Err(Diagnostic::error(
            "E-AMBIGUOUS",
            format!("`{}` names {} parameters here", name.text, right_kind.len()),
        )
        .with_label(name.span, "which one is meant can't be told by name")
        .with_note("pass them by position")),
    }
}

/// `(x := e)` for an implicit parameter, or `[x := e]` for an explicit one
/// (D1093).
fn wrong_bracket(name: &stitchwort_syntax::ast::Name, written_explicit: bool) -> Diagnostic {
    let x = &name.text;
    let (kind, fix) = if written_explicit {
        ("an implicit", format!("[{x} := …]"))
    } else {
        ("an explicit", format!("({x} := …)"))
    };
    Diagnostic::error(
        "E-NAMED-BRACKET",
        format!("`{x}` is {kind} parameter: write `{fix}`"),
    )
    .with_label(name.span, format!("`{x}` is {kind} parameter"))
    .with_note(
        "round brackets name an explicit parameter and square brackets an implicit or `auto` \
         one, as in declarations",
    )
}

/// A name the signature doesn't have, or a call whose signature isn't known.
fn unknown(cx: &Ctx, sig: &Signature, name: &stitchwort_syntax::ast::Name) -> Diagnostic {
    let _ = cx;
    if sig.unknown() {
        return Diagnostic::unknown_name("the parameter names of this function aren't known here")
            .with_label(name.span, format!("`{}` can't be found by name", name.text))
            .with_note(
                "names come from a declared signature or a type annotation; add one, as in \
             `let g: (low: Nat) -> (high: Nat) -> Nat := …`",
            );
    }
    if sig.stuck && sig.params.is_empty() {
        return Diagnostic::unknown_name("the parameter names of this function aren't known here")
            .with_label(name.span, format!("`{}` can't be found by name", name.text))
            .with_note("its type doesn't compute to a function type here");
    }
    let mut d = Diagnostic::unknown_name(format!(
        "this function has no parameter named `{}`",
        name.text
    ))
    .with_label(name.span, "not a parameter of this function");
    let shown: Vec<String> = (sig.params.iter().enumerate())
        .filter(|(_, p)| !p.name.is_empty() && &*p.name != "_" && !p.name.starts_with('%'))
        .map(|(i, p)| match p.icit {
            Icit::Explicit if p.default => {
                let value = (sig.defaults.as_ref())
                    .and_then(|d| crate::defaults::default_value(cx, d.arg(i)))
                    .unwrap_or_else(|| "…".to_string());
                format!("`({} := {value})`", p.name)
            }
            Icit::Explicit => format!("`({})`", p.name),
            Icit::Implicit => format!("`[{}]`", p.name),
            Icit::Auto => format!("`[auto {}]`", p.name),
        })
        .collect();
    d = if shown.is_empty() {
        d.with_note("its parameters have no names")
    } else {
        d.with_note(format!(
            "its parameters are {} (round brackets: explicit, square: implicit)",
            list(shown)
        ))
    };
    if sig.stuck {
        d = d.with_note(
            "its result type is computed from its arguments: the names of what that takes are \
             found once every explicit parameter before them is given",
        );
    }
    if sig.open {
        d = d.with_note(
            "the names of what its result takes aren't known here; add a type annotation to \
             name them",
        );
    }
    d
}

fn duplicate(name: &stitchwort_syntax::ast::Name, earlier: Fill) -> Diagnostic {
    let d = Diagnostic::error(
        "E-DUPLICATE-ARGUMENT",
        format!("`{}` is given twice", name.text),
    )
    .with_label(name.span, "given again here");
    match earlier {
        Fill::Arg(arg) => d.with_label(arg_span(&arg), "already given here"),
        Fill::Receiver => d.with_note(format!(
            "`{}` is the parameter the value before the `.` fills",
            name.text
        )),
    }
}

/// An argument as it's applied in its place: `(x := e)` as `e`.
fn placed(arg: Arg) -> Arg {
    match arg {
        Arg::NamedExplicit(_, value) => Arg::Explicit(value),
        other => other,
    }
}

/// Where an argument is written.
fn arg_span(arg: &Arg) -> stitchwort_syntax::Span {
    match arg {
        Arg::Explicit(e) => e.span(),
        Arg::Named(n, e) | Arg::NamedExplicit(n, e) => n.span.to(e.span()),
        Arg::Piped(p) => p.span,
        Arg::Default(_) => stitchwort_syntax::Span::NOWHERE,
    }
}

/// How many explicit parameters a call reaches before it becomes a function
/// of a missing one (or all it reaches, if none is missing): for deciding
/// whether the call performs operations (`effects::call_performs`). `None`
/// if the arguments can't be matched.
pub(crate) fn reached(
    cx: &Ctx,
    ty: &Value,
    call: &Expr,
    args: &[&Expr],
    extra: usize,
    defaults: Option<HeadDefaults>,
) -> Option<usize> {
    let mut sig = signature(cx, ty).ok()?;
    if let Some(defaults) = defaults {
        sig = sig.with_defaults(defaults);
    }
    // The value piped in: the first positional argument (any expression
    // stands for it).
    let mut written: Vec<Arg> = (0..extra).map(|_| Arg::Explicit(call)).collect();
    written.extend(args.iter().map(|a| crate::check::arg_of(a)));
    let slots = plan(cx, &sig, &written, None).ok()?;
    let mut count = 0;
    for slot in &slots {
        match slot {
            Slot::Missing(_) => return Some(count),
            Slot::Given(Arg::Named(..)) => {}
            _ => count += 1,
        }
    }
    Some(count)
}

/// Applies `head` to `slots` (a [`plan`] without a receiver), as
/// `check::apply_args` does, with each missing parameter bound by a lambda
/// around the call (§4.2 rule 3): `clampTo (high := 10)` is
/// `low value => clampTo low 10 value`. The arguments after a missing
/// parameter are elaborated inside the lambda (§4.5 R4). A stage of the
/// function reached after a missing parameter runs inside the lambda, each
/// time it's called (§4.5 R3): with
/// `f: (x: Nat) -> {Log} ((y: Nat) -> (z: Nat) -> Nat)`, `f (z := 3)` is
/// `x => (run f x into g, then y => g y 3)`, of type
/// `(x: Nat) -> {Log} ((y: Nat) -> Nat)`.
pub(crate) fn apply_slots(
    cx: &mut Ctx,
    head: (Term, Value),
    slots: &[Slot],
) -> Result<(Term, Value)> {
    if !slots.iter().any(|s| matches!(s, Slot::Missing(_))) {
        let args = positional(slots).expect("no receiver here");
        return crate::check::apply_args(cx, head, &args);
    }
    let mark = cx.mark();
    let base = cx.level();
    crate::queue::framed(
        cx,
        |cx| match bind_missing(cx, head.clone(), slots, base, false) {
            // `x… => call`, annotated for the kernel, which doesn't infer a
            // lambda's type.
            Ok((term, ty, Some(pi))) => Ok((Term::Ann(Rc::new(term), Rc::new(pi)), ty)),
            Ok((term, ty, None)) => Ok((term, ty)),
            Err(e) => {
                cx.reset(mark);
                Err(e)
            }
        },
        |_| RigidFrame {
            head: head.clone(),
            slots: slots.iter().map(OwnedSlot::of).collect(),
        },
    )
}

/// A call that leaves out explicit parameters, as an error frame (D2091):
/// [`rigid_notes`] on a type mismatch inside it, also for a check inside it
/// that waits and fails later. It keeps the call, which the notes are
/// worked out from.
struct RigidFrame {
    head: (Term, Value),
    slots: Vec<OwnedSlot>,
}

impl crate::queue::ErrorFrame for RigidFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        if e.code != "E-TYPE-MISMATCH" {
            return e;
        }
        let slots: Vec<Slot> = self.slots.iter().map(OwnedSlot::slot).collect();
        let notes = rigid_notes(cx, self.head.clone(), &slots);
        notes.into_iter().fold(e, |e, note| e.with_note(note))
    }
}

/// A [`Slot`] that owns what it holds, for [`RigidFrame`].
enum OwnedSlot {
    Explicit(Expr),
    Named(stitchwort_syntax::ast::Name, Expr),
    NamedExplicit(stitchwort_syntax::ast::Name, Expr),
    Piped(Piped),
    Default(crate::defaults::DefaultRef),
    Missing(Name),
    Receiver,
}

impl OwnedSlot {
    fn of(slot: &Slot) -> OwnedSlot {
        match slot {
            Slot::Given(Arg::Explicit(e)) => OwnedSlot::Explicit((*e).clone()),
            Slot::Given(Arg::Named(n, e)) => OwnedSlot::Named((*n).clone(), (*e).clone()),
            Slot::Given(Arg::NamedExplicit(n, e)) => {
                OwnedSlot::NamedExplicit((*n).clone(), (*e).clone())
            }
            Slot::Given(Arg::Piped(p)) => OwnedSlot::Piped((*p).clone()),
            Slot::Given(Arg::Default(d)) => OwnedSlot::Default(*d),
            Slot::Missing(x) => OwnedSlot::Missing(x.clone()),
            Slot::Receiver => OwnedSlot::Receiver,
        }
    }

    fn slot(&self) -> Slot<'_> {
        match self {
            OwnedSlot::Explicit(e) => Slot::Given(Arg::Explicit(e)),
            OwnedSlot::Named(n, e) => Slot::Given(Arg::Named(n, e)),
            OwnedSlot::NamedExplicit(n, e) => Slot::Given(Arg::NamedExplicit(n, e)),
            OwnedSlot::Piped(p) => Slot::Given(Arg::Piped(p)),
            OwnedSlot::Default(d) => Slot::Given(Arg::Default(*d)),
            OwnedSlot::Missing(x) => Slot::Missing(x.clone()),
            OwnedSlot::Receiver => Slot::Receiver,
        }
    }
}

/// A term and its type.
type Typed = (Term, Value);

/// [`apply_slots`]: `head` applied to `slots`, with the missing parameters
/// bound by lambdas, `base` being the level outside all of them. `inside`
/// says whether this is inside one already, where a stage of the function is
/// run (into a variable, in its own row) rather than left to the caller.
/// When the result is a lambda, its type is also given as a term, for
/// [`apply_slots`]'s annotation.
fn bind_missing(
    cx: &mut Ctx,
    head: Typed,
    slots: &[Slot],
    base: usize,
    inside: bool,
) -> Result<(Term, Value, Option<Term>)> {
    let g = cx.g();
    let mut stages = crate::effects::Stages::new();
    let (mut term, mut ty) = head;
    let mut chunk: Vec<Arg> = Vec::new();
    for (i, slot) in slots.iter().enumerate() {
        let name = match slot {
            Slot::Given(arg) => {
                chunk.push(*arg);
                continue;
            }
            Slot::Receiver => unreachable!("dot notation passes its receiver as an argument"),
            Slot::Missing(name) => name,
        };
        (term, ty) = apply_chunk(cx, &mut stages, (term, ty), &chunk, base, inside)?;
        if inside && let Some(ran) = stages.run(cx, term.clone(), ty.clone())? {
            (term, ty) = ran;
        }
        (term, ty) = crate::check::insert(cx, term, ty)?;
        let (dom, cod) = crate::check::function_parts(cx, &ty)?;
        let mark = cx.mark();
        let at = cx.level();
        cx.bind_hidden((*name).clone(), dom.clone());
        let applied = (
            Term::app(term.shift(&g, 1, 0)?, Term::Var(0)),
            cod.apply(&g, cx.env[at].clone())?,
        );
        let (body, body_ty, _) = bind_missing(cx, applied, &slots[i + 1..], base, true)?;
        let body_ty = cx.quote_folded(&body_ty)?;
        let dom = crate::check::quote_folded(&g, at, &dom)?;
        cx.reset(mark);
        let pi = Term::Pi(
            (*name).clone(),
            Icit::Explicit,
            Rc::new(dom),
            Rc::new(body_ty),
            ProofMark::Unknown,
        );
        let lam = Term::Lam(
            (*name).clone(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        );
        let pi_value = cx.eval(&pi)?;
        if !stages.ran() {
            return Ok((lam, pi_value, Some(pi)));
        }
        let (term, ty) = stages.finish(cx, lam, pi_value)?;
        return Ok((term, ty, None));
    }
    (term, ty) = apply_chunk(cx, &mut stages, (term, ty), &chunk, base, inside)?;
    let (term, ty) = stages.finish(cx, term, ty)?;
    Ok((term, ty, None))
}

/// Applies `head` to `args`, as `check::apply_args` does. Inside a lambda
/// (`inside`), a stage of the function reached before the last argument is
/// run first (`effects::Stages::run`), so the arguments are then applied
/// one at a time. A value piped in, elaborated outside the lambdas (at level
/// `base`), is shifted past what has been bound since.
fn apply_chunk(
    cx: &mut Ctx,
    stages: &mut crate::effects::Stages,
    head: Typed,
    args: &[Arg],
    base: usize,
    inside: bool,
) -> Result<Typed> {
    let explicit = (args.iter())
        .filter(|a| !matches!(a, Arg::Named(..)))
        .count();
    if !inside || explicit == 0 || !crate::effects::Stages::ahead(cx, &head.1, explicit - 1)? {
        return apply_shifted(cx, head, args, base);
    }
    let (mut term, mut ty) = head;
    for arg in args {
        if !matches!(arg, Arg::Named(..))
            && let Some(ran) = stages.run(cx, term.clone(), ty.clone())?
        {
            (term, ty) = ran;
        }
        (term, ty) = apply_shifted(cx, (term, ty), std::slice::from_ref(arg), base)?;
    }
    Ok((term, ty))
}

/// `check::apply_args`, with a value piped in (elaborated at level `base`)
/// shifted past the variables bound since.
fn apply_shifted(cx: &mut Ctx, head: Typed, args: &[Arg], base: usize) -> Result<Typed> {
    let depth = cx.level() - base;
    if depth == 0 || !args.iter().any(|a| matches!(a, Arg::Piped(_))) {
        return crate::check::apply_args(cx, head, args);
    }
    let g = cx.g();
    let mut shifted: Vec<Piped> = Vec::new();
    for arg in args {
        if let Arg::Piped(p) = arg {
            shifted.push(Piped {
                term: p.term.shift(&g, depth, 0)?,
                ty: p.ty.clone(),
                span: p.span,
                origin: p.origin,
            });
        }
    }
    let mut next = shifted.iter();
    let args: Vec<Arg> = (args.iter())
        .map(|a| match a {
            Arg::Piped(_) => Arg::Piped(next.next().expect("shifted above")),
            other => *other,
        })
        .collect();
    crate::check::apply_args(cx, head, &args)
}

/// [`apply_slots`] with the missing parameters given unknowns rather than
/// bound, for the note of [`rigid_note`]: what unification makes of them.
/// Stages are not run.
fn infer_missing(cx: &mut Ctx, head: Typed, slots: &[Slot]) -> Result<Vec<(Name, Value)>> {
    let g = cx.g();
    let mut unknowns: Vec<(Name, Value)> = Vec::new();
    let (mut term, mut ty) = head;
    let mut chunk: Vec<Arg> = Vec::new();
    for slot in slots {
        match slot {
            Slot::Given(arg) => chunk.push(*arg),
            Slot::Receiver => unreachable!("dot notation passes its receiver as an argument"),
            Slot::Missing(name) => {
                (term, ty) = crate::check::apply_args(cx, (term, ty), &chunk)?;
                chunk.clear();
                (term, ty) = crate::check::insert(cx, term, ty)?;
                let (dom, cod) = crate::check::function_parts(cx, &ty)?;
                let meta = cx.fresh_meta_of(&dom);
                let value = cx.eval(&meta)?;
                unknowns.push(((*name).clone(), value.clone()));
                term = Term::app(term, meta);
                ty = cod.apply(&g, value)?;
            }
        }
    }
    crate::check::apply_args(cx, (term, ty), &chunk)?;
    Ok(unknowns)
}

/// A type mismatch in a call with missing parameters: they're variables,
/// so the call must work for every value of them (§4.2 rule 5). If giving
/// them unknowns instead would have worked, the note says what to write.
fn rigid_notes(cx: &mut Ctx, head: (Term, Value), slots: &[Slot]) -> Vec<String> {
    let missing: Vec<&Name> = (slots.iter())
        .filter_map(|s| match s {
            Slot::Missing(name) => Some(name),
            _ => None,
        })
        .collect();
    let solved: Vec<String> =
        crate::undo::only_to_say(cx, |cx| match infer_missing(cx, head, slots) {
            Ok(unknowns) => unknowns
                .iter()
                .filter_map(|(x, value)| {
                    let forced = force(&cx.g(), value.clone()).ok()?;
                    if matches!(forced, Value::Neutral(Head::Meta(_), _)) {
                        return None;
                    }
                    Some(format!("`({x} := {})`", cx.show(&forced)))
                })
                .collect(),
            Err(_) => Vec::new(),
        });
    let names = list(missing.iter().map(|x| format!("`{x}`")).collect());
    let mut notes = vec![format!(
        "this call leaves out {names}, so it must work for every value of {}",
        if missing.len() == 1 { "it" } else { "them" }
    )];
    if !solved.is_empty() {
        notes.push(format!(
            "to give a particular value, write {}",
            list(solved)
        ));
    }
    notes
}

/// For each parameter of a function of type `ty`, as [`signature`] walks
/// it, the earlier parameters its type mentions.
pub(crate) fn dependencies(cx: &Ctx, ty: &Value) -> Result<Vec<Vec<usize>>> {
    let g = cx.g();
    let base = cx.level();
    let mut ty = ty.clone();
    let mut out: Vec<Vec<usize>> = Vec::new();
    loop {
        if let Value::Neutral(Head::Meta(_), _) = ty {
            return Ok(out);
        }
        if let Some((_, value)) = crate::effects::comp_parts_at(cx, base + out.len(), &ty)? {
            ty = value;
            continue;
        }
        let Value::Pi(_, _, dom, cod, binder) = force(&g, ty.clone())? else {
            return Ok(out);
        };
        let i = out.len();
        let dom = quote_or_written(&g, base + i, &dom)?.0;
        out.push((0..i).filter(|j| dom.mentions(i - 1 - j)).collect());
        ty = cod.open(&g, base + i, binder)?;
    }
}

/// Which of `args` (by index) fills each parameter of `sig`, as [`plan`]
/// matches them; `None` if they don't match.
pub(crate) fn filled_by(cx: &Ctx, sig: &Signature, args: &[Arg]) -> Option<Vec<Option<usize>>> {
    let (filled, _) = fill(cx, sig, args, None, false).ok()?;
    let value = |arg: &Arg| -> Option<*const Expr> {
        match arg {
            Arg::Explicit(e) | Arg::Named(_, e) | Arg::NamedExplicit(_, e) => {
                Some(*e as *const Expr)
            }
            Arg::Piped(_) | Arg::Default(_) => None,
        }
    };
    Some(
        filled
            .iter()
            .map(|f| match f {
                Some(Fill::Arg(arg)) => {
                    let target = value(arg)?;
                    args.iter().position(|a| value(a) == Some(target))
                }
                _ => None,
            })
            .collect(),
    )
}

/// `a`, `a and b`, `a, b and c`.
pub(crate) fn list(items: Vec<String>) -> String {
    match items.len() {
        0 => String::new(),
        1 => items[0].clone(),
        n => format!("{} and {}", items[..n - 1].join(", "), items[n - 1]),
    }
}
