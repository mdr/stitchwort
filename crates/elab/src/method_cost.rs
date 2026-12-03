//! `M.cost` for an interface method `M` (`Ord.compare.cost`): what one
//! call of the instance's field costs, without the call of the method
//! itself (docs/proposals/derived-instance-times.md, option A). It is the
//! cost function a time derivation passes for that method
//! ([`Elaborator::instance_method_cost`]), so a statement about
//! `Set.contains.time trees key Ord.compare.cost` is about the very term
//! a caller's time function has there.
//!
//! The instance is found as for a call of `M`: an unknown for the type and
//! an `auto` obligation for its dictionary. The cost is a property of the
//! dictionary's term, so nothing is built until that is known: until then
//! a queued check stands for it ([`Waiting`]), with the method's type,
//! `Nat` for its result.

use std::rc::Rc;

use stitchwort_core::value::{Head, force};
use stitchwort_core::{DataId, Icit, Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::Name as AstName;

use crate::check::{Ctx, Result, implicit_arg};
use crate::queue::Resumed;

/// `name` elaborated, if it is `M.cost` for an interface method `M`.
pub(crate) fn infer(cx: &mut Ctx, name: &AstName) -> Option<Result<(Term, Value)>> {
    let (iface, field) = cx.e.named_method_cost(&name.text)?;
    let first = name.text.split('.').next().unwrap_or_default();
    if cx.lookup(first).is_some() {
        return None;
    }
    Some(elaborate(cx, name, iface, field))
}

fn elaborate(cx: &mut Ctx, name: &AstName, iface: DataId, field: usize) -> Result<(Term, Value)> {
    let method = cx.e.tables.interfaces[&iface].methods[field];
    let parameter = match cx.e.kernel.def(method).ty().strip_loc() {
        Term::Pi(_, _, parameter, _, _) => parameter.clone(),
        _ => unreachable!("a method takes its interface's parameter"),
    };
    let parameter = cx.eval(&parameter)?;
    let arg = implicit_arg(cx, Icit::Implicit, &parameter);
    let goal = Value::Data(iface, vec![cx.eval(&arg)?].into());
    let dict = implicit_arg(cx, Icit::Auto, &goal);
    let ty =
        (cx.e.method_cost_type(iface, field, &arg, &dict)).map_err(|why| refused(name, &why))?;
    let result = cx.eval(&ty)?;
    let check = Waiting {
        name: name.clone(),
        iface,
        field,
        arg,
        dict,
        ty,
    };
    let term = match check.cost(cx)? {
        Resumed::Waiting(needs) => {
            let error = cx
                .error(
                    "E-CANNOT-INFER",
                    format!("can't tell which instance `{}` is the cost for", name.text),
                    "its type isn't known here",
                )
                .with_note(format!(
                    "say the type: `({}: T → T → Nat)`, or give it arguments of that type",
                    name.text
                ));
            crate::queue::queue(cx, Rc::new(check), needs, result.clone(), error)?
        }
        Resumed::Done(term) => term,
        _ => unreachable!("a cost is a term or waits"),
    };
    Ok((term, result))
}

/// A method's cost whose instance isn't known yet.
struct Waiting {
    name: AstName,
    iface: DataId,
    field: usize,
    /// The interface's argument and its dictionary, unknowns when made, and
    /// the cost's type, in the context it was written in.
    arg: Term,
    dict: Term,
    ty: Term,
}

impl Waiting {
    /// The cost, once the type's head and then the whole dictionary are
    /// known.
    fn cost(&self, cx: &mut Ctx) -> Result<Resumed> {
        let unknown = |v: &Value| matches!(v, Value::Neutral(Head::Meta(_), _));
        let arg = force(&cx.g(), cx.eval(&self.arg)?)?;
        if unknown(&arg) {
            return Ok(Resumed::Waiting(arg));
        }
        cx.e.solve_tree(&self.dict, true)?;
        let dict = force(&cx.g(), cx.eval(&self.dict)?)?;
        if unknown(&dict) {
            return Ok(Resumed::Waiting(dict));
        }
        if let Some(m) = crate::interfaces::unsolved_in(cx, &dict)? {
            return Ok(Resumed::Waiting(crate::queue::on(m)));
        }
        let dict = cx.quote_folded(&dict)?;
        if matches!(dict.spine().0, Term::Var(_)) {
            let why = "the instance here is a parameter, so what its method costs isn't known";
            return Err(refused(&self.name, why));
        }
        let cost = (cx.e.instance_method_cost(self.iface, self.field, &dict))
            .map_err(|why| refused(&self.name, &why))?;
        Ok(Resumed::Done(Term::Ann(
            Rc::new(cost),
            Rc::new(self.ty.clone()),
        )))
    }
}

impl crate::queue::Check for Waiting {
    fn resume(&self, cx: &mut Ctx) -> Result<Resumed> {
        self.cost(cx)
    }

    fn display(&self, _cx: &Ctx) -> Option<String> {
        Some(self.name.text.to_string())
    }
}

/// `E-NO-TIME` for a method's cost that can't be given, and why.
fn refused(name: &AstName, why: &str) -> Diagnostic {
    Diagnostic::error("E-NO-TIME", format!("`{}` has no cost here", name.text))
        .with_label(name.span, format!("why: {why}"))
        .with_note(
            "`M.cost` is what one call of the method `M` costs at a known instance (a type's \
         derived or declared one). Where the instance is a parameter (`[auto ord: Ord k]`), \
         its cost isn't known: take the cost as a parameter instead, `(compareTime: k → k → \
         Nat)`, as std's lemmas do (docs/syntax.md, \"Time functions\")",
        )
}
