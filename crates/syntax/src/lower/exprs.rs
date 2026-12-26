//! Expressions: dispatch on the kind, one function per kind (or small
//! family), and the expansions of the shorthand they hold ([`chain`],
//! [`binary`], [`prefix_op`], [`piped`]).
//!
//! Some kinds lower differently by where they are, which the caller says:
//! an application's argument `-x` is a [`NegForm::Argument`] and its
//! argument `C { … }` is marked as one; a `(f a)` at the head of an
//! application with arguments is [`Expr::Bracketed`], and so is a list's
//! only item `(a ..< b)`. Everywhere else brackets leave no trace.

use super::sections::{compose, fill_receiver, leads_with_section, ne_form, section_dot};
use crate::Span;
use crate::ast::{
    BinOp, Bracket, CHAIN, Expr, Name, NegForm, NodeId, RewriteEnd, SECTION, is_composition,
};
use crate::lexer::Tok;
use crate::negation::{argument_minus, negative_numeral};
use crate::tree::{Element, Leaf, Node, NodeKind};

use super::access::{at_most, required};
use super::decls::name;
use super::{Lower, Lowering, Unsupported};

impl<'f> Lower<'f> {
    /// The expression an element of the tree is.
    pub(crate) fn expr(&self, element: Element<'f>) -> Lowering<Expr> {
        match element {
            Element::Leaf(leaf) => leaf_expr(leaf),
            Element::Node(node) => self.node_expr(node),
        }
    }

    /// The expression a node is. Each kind's function is out of line, so
    /// that this one, which every level of a nested expression goes
    /// through, keeps a small frame (the depth is bounded by stack, as the
    /// parser's is).
    fn node_expr(&self, node: Node<'f>) -> Lowering<Expr> {
        if self.stack.exceeded() {
            return Err(self.too_deep(node));
        }
        use NodeKind::*;
        match node.kind() {
            Paren => self.paren(node),
            Unit => unit(node),
            Annotation => self.annotation(node),
            Tuple => self.tuple(node),
            NamedArg => self.named_arg(node),
            List => self.list(node),
            Spread => self.spread(node),
            GuardedItem => self.guarded_item(node),
            Comprehension => self.comprehension(node),
            Record => self.record(node),
            CtorFields => self.ctor_fields_expr(node),
            // A method section's arguments are its own: `.f a` is
            // `%section => %section.f a`.
            App if node.children().next().and_then(section_dot).is_some() => {
                self.method_section(node)
            }
            App => self.app(node),
            FieldAccess => self.field_access(node),
            Prefix => self.prefix(node, false),
            Binary => self.binary(node),
            Chain => self.chain(node),
            Membership => self.membership(node),
            Range => self.range(node),
            Pipe => self.pipe(node),
            Arrow => self.arrow(node),
            Iff => self.iff(node),
            Interpolated => self.interpolated(node),
            Universe => universe(node),
            Include => include(node),
            FunctionType => self.function_type(node),
            Effect => self.effect(node),
            Section => self.section(node),
            OperatorSection => self.operator_section(node),
            Block => self.block(node),
            LetExpr => self.let_expr(node),
            Seq => self.seq(node),
            Lambda => self.lambda(node),
            Exists => self.exists(node),
            Forall => self.forall(node),
            If => self.if_expr(node),
            ClauseLambda => self.clause_lambda(node),
            Match => self.match_expr(node),
            Handle => self.handle(node),
            Reify => self.reify(node),
            Induct => self.induct(node),
            Calc => self.calc(node),
            Rewrite => self.rewrite(node),
            Omega | Ring => self.with_facts(node),
            Cases => self.cases(node),
            Walk => self.walk(node),
            Facts => self.facts(node),
            // Tokens the parser skipped past a syntax error it recovered
            // from: not looked inside.
            Error if !node.root().recoveries().is_empty() => skipped(node),
            kind => Err(Unsupported::Kind(kind)),
        }
    }

    /// The expression `part` of `parent`; if it isn't there because the
    /// parser ran out where it should have been and recovered (R1), a
    /// missing expression at the end of `parent`'s last token.
    pub(super) fn part_or_missing(
        &self,
        part: Option<Element<'f>>,
        parent: Node<'f>,
        what: &'static str,
    ) -> Lowering<Expr> {
        match part {
            Some(part) => self.expr(part),
            None if !parent.root().recoveries().is_empty() => {
                let end = super::definitions::last_token(parent)
                    .ok_or(Unsupported::Missing(parent.kind(), what))?;
                Ok(Expr::Missing(Span {
                    start: end.end,
                    ..end
                }))
            }
            None => Err(Unsupported::Missing(parent.kind(), what)),
        }
    }

    /// `(e)`: `e`, the brackets leaving no trace (but see [`Self::app`],
    /// [`Self::list`] and [`bracket`]).
    #[inline(never)]
    fn paren(&self, node: Node<'f>) -> Lowering<Expr> {
        at_most(node, 3)?;
        let inner = node.after(&Tok::LParen);
        let mut inner = self.expr(required(inner, NodeKind::Paren, "its expression")?)?;
        bracket(&mut inner);
        Ok(inner)
    }

    /// `(e : T)`
    #[inline(never)]
    fn annotation(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Annotation;
        at_most(node, 5)?;
        let inner = required(node.after(&Tok::LParen), kind, "its expression")?;
        let ty = required(node.after(&Tok::Colon), kind, "its type")?;
        Ok(Expr::Ann(
            Box::new(self.expr(inner)?),
            Box::new(self.expr(ty)?),
            whole(node)?,
        ))
    }

    /// `(a, b, c)`: `(a, (b, c))`, the outermost pair covering the
    /// brackets and each inner one running from its first component to the
    /// closing bracket.
    #[inline(never)]
    fn tuple(&self, node: Node<'f>) -> Lowering<Expr> {
        let items = items(node, &[Tok::LParen, Tok::Comma, Tok::RParen])
            .into_iter()
            .map(|item| self.expr(item))
            .collect::<Lowering<Vec<_>>>()?;
        tuple_of(node, items)
    }

    /// `(x := e)` or `[x := e]`, an argument by name; `[decreasing := p]`.
    #[inline(never)]
    fn named_arg(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::NamedArg;
        let mut leaves = node.own_leaves();
        let open = required(leaves.next(), kind, "its bracket")?;
        let bracket = match open.tok() {
            Tok::LParen => Bracket::Round,
            Tok::LBracket => Bracket::Square,
            _ => return Err(Unsupported::Missing(kind, "its bracket")),
        };
        let label = required(leaves.next(), kind, "its name")?;
        let label = match label.tok() {
            Tok::KwDecreasing => Name {
                text: "decreasing".to_string(),
                span: label.span(),
            },
            _ => required(name(label), kind, "its name")?,
        };
        let value = required(node.after(&Tok::ColonEq), kind, "its value")?;
        Ok(Expr::NamedArg(
            label,
            Box::new(self.expr(value)?),
            whole(node)?,
            bracket,
        ))
    }

    /// `[a, b, ..xs]`. A list of one bracketed range, `[(0 ..< n)]`, keeps
    /// its brackets as [`Expr::Bracketed`], so `W-RANGE-IN-BRACKETS`, which
    /// warns about `[0 ..< n]`, stays quiet. A trailing comma changes nothing
    /// (the formatter's tree check relies on it).
    #[inline(never)]
    pub(super) fn list(&self, node: Node<'f>) -> Lowering<Expr> {
        let items = items(node, &[Tok::LBracket, Tok::Comma, Tok::RBracket])
            .into_iter()
            .map(|item| Ok((item, self.expr(item)?)))
            .collect::<Lowering<Vec<_>>>()?;
        list_of(node, items)
    }

    /// `..xs` in a list.
    #[inline(never)]
    fn spread(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Spread;
        let dots = required(node.first_leaf_is(&Tok::DotDot), kind, "`..`")?;
        let list = required(node.after(&Tok::DotDot), kind, "its list")?;
        let list = self.expr(list)?;
        let span = dots.span().to(list.span());
        Ok(Expr::Spread(Box::new(list), span))
    }

    /// `if c => x` in a list: the spread `..(if c then [x] else [])`, and
    /// `if c => ..xs` the spread `..(if c then xs else [])`, the same terms
    /// those spellings lower to (docs/proposals/collection-literals.md
    /// §5.4). The pieces made up span the whole item. `for … => x` is the
    /// spread of the comprehension `[for … => x]`, the term that spelling
    /// lowers to.
    #[inline(never)]
    fn guarded_item(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::GuardedItem;
        let span = whole(node)?;
        if node.first_leaf_is(&Tok::KwFor).is_some() {
            return Ok(Expr::Spread(Box::new(self.comprehension(node)?), span));
        }
        let guard = self.guard(required(
            node.child(NodeKind::Guard),
            kind,
            "its condition",
        )?)?;
        let then = match required(node.after(&Tok::FatArrow), kind, "its item")? {
            Element::Node(spread) if spread.kind() == NodeKind::Spread => {
                self.expr(required(spread.after(&Tok::DotDot), kind, "its list")?)?
            }
            item => Expr::List(vec![self.expr(item)?], span),
        };
        let chosen = Expr::If {
            binder: guard.binder,
            cond: Box::new(guard.cond),
            then: Box::new(then),
            otherwise: Box::new(Expr::List(Vec::new(), span)),
            span,
        };
        Ok(Expr::Spread(Box::new(chosen), span))
    }

    /// `{ x = e, y }` (a punned `y` is `y = y`), or an update
    /// `{ base | x = e }`.
    #[inline(never)]
    fn record(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Record;
        let base = match node.leaf(&Tok::Pipe) {
            Some(_) => {
                let base = required(node.after(&Tok::LBrace), kind, "its base")?;
                Some(Box::new(self.expr(base)?))
            }
            None => None,
        };
        // The fields follow the `|` of an update, or the `{`.
        let mut fields = Vec::new();
        let mut in_fields = base.is_none();
        for child in node.children() {
            match child {
                Element::Leaf(leaf) => match leaf.tok() {
                    Tok::Pipe => in_fields = true,
                    Tok::Lower(_) if in_fields => {
                        let field = name(leaf).expect("a name");
                        fields.push((field.clone(), Expr::Var(field)));
                    }
                    _ => {}
                },
                Element::Node(field) if in_fields => {
                    if field.kind() != NodeKind::RecordField {
                        return Err(Unsupported::Missing(kind, "a field"));
                    }
                    fields.push(self.record_field(field)?);
                }
                Element::Node(_) => {}
            }
        }
        Ok(Expr::Record {
            base,
            fields,
            span: whole(node)?,
        })
    }

    /// `x = e` in a record.
    fn record_field(&self, node: Node<'f>) -> Lowering<(Name, Expr)> {
        let kind = NodeKind::RecordField;
        let field = node.own_leaves().next().and_then(name);
        let field = required(field, kind, "its name")?;
        let value = required(node.after(&Tok::Equals), kind, "its value")?;
        Ok((field, self.expr(value)?))
    }

    /// A `C { … }` that isn't an argument, out of line to keep the
    /// two-part result out of [`Self::node_expr`]'s frame.
    #[inline(never)]
    fn ctor_fields_expr(&self, node: Node<'f>) -> Lowering<Expr> {
        self.ctor_fields(node, false).map(Argument::into_expr)
    }

    /// `C { x = e }`: kept as [`Expr::CtorFields`] for the elaborator to
    /// read as construction by name or a record argument, as `C` is
    /// declared; `argument` says it is an application's argument. An
    /// update `C { r | x = e }` is never a construction: `C` applied to the
    /// updated record, except as an argument, where it stays a
    /// [`Expr::CtorFields`] with its base for a brace-declared `C` to be
    /// refused.
    #[inline(never)]
    fn ctor_fields(&self, node: Node<'f>, argument: bool) -> Lowering<Argument> {
        let kind = NodeKind::CtorFields;
        let ctor = node.own_leaves().next().and_then(name);
        let ctor = required(ctor, kind, "its constructor")?;
        let record = required(node.child(NodeKind::Record), kind, "its record")?;
        let mut record = self.record(record)?;
        let Expr::Record { base, fields, span } = &mut record else {
            unreachable!("a record lowers to a record")
        };
        if base.is_some() && !argument {
            return Ok(Argument::Two(Expr::Var(ctor), record));
        }
        let (base, fields, span) = (base.take(), std::mem::take(fields), *span);
        Ok(Argument::One(Expr::CtorFields {
            span: ctor.span.to(span),
            ctor,
            base,
            fields,
            argument,
        }))
    }

    /// `f a b`: `App(App(f, a), b)`, one node however many arguments; a
    /// call `f()`, its argument a `Unit`. A call in brackets with arguments
    /// after it, `(f a) b`, keeps the brackets as [`Expr::Bracketed`], which
    /// finish the call.
    #[inline(never)]
    fn app(&self, node: Node<'f>) -> Lowering<Expr> {
        let mut parts = node.children();
        let head = required(parts.next(), NodeKind::App, "its function")?;
        let mut parts = parts.peekable();
        let mut expr = self.call_head(head, parts.peek().is_some())?;
        for arg in parts {
            self.apply(&mut expr, arg)?;
        }
        Ok(*expr)
    }

    /// The function of a call, with `arguments` after it or not. Boxed and
    /// in a frame of its own, for the same reason as
    /// [`Self::section_head`].
    #[inline(never)]
    fn call_head(&self, head: Element<'f>, arguments: bool) -> Lowering<Box<Expr>> {
        let expr = Box::new(self.expr(head)?);
        // Its first token, which may be inside a child: `(f)()` is a call.
        let bracketed = match head {
            Element::Node(head) => head
                .token_range()
                .next()
                .is_some_and(|first| self.tree.tokens()[first].tok == Tok::LParen),
            Element::Leaf(_) => false,
        };
        // A composition has no defaults to fill, and its call written
        // flat, `compose g f x`, is the one whose effects the elaborator
        // reads through.
        if bracketed && matches!(*expr, Expr::App(..)) && !is_composition(&expr) && arguments {
            let span = whole_element(head)?;
            return Ok(Box::new(Expr::Bracketed(expr, span)));
        }
        Ok(expr)
    }

    /// `f` applied to the argument `arg`. Out of line, and with `f` by
    /// reference: the argument recurses from here, so this frame, not the
    /// caller's larger one, is what each level of `f (f (…))` adds.
    #[inline(never)]
    pub(super) fn apply(&self, f: &mut Expr, arg: Element<'f>) -> Lowering<()> {
        if let Element::Node(node) = arg
            && node.kind() == NodeKind::CtorFields
        {
            return self.apply_ctor_fields(f, node);
        }
        // An argument that is a bracket left open (`g (`) makes the whole
        // call missing: checking `n` as a function applied to nothing would
        // be a second error for the one the parser reported.
        if let Element::Node(node) = arg
            && node.kind() == NodeKind::Error
            && !node.root().recoveries().is_empty()
        {
            let span = f.span().to(whole(node)?);
            *f = Expr::Missing(span);
            return Ok(());
        }
        let arg = self.argument(arg)?;
        let head = Box::new(std::mem::replace(f, Expr::Hole(Span::NOWHERE)));
        *f = Expr::App(head, arg);
        Ok(())
    }

    /// `f C { … }`: `f` applied to the [`Expr::CtorFields`], which the
    /// elaborator reads by how `C` is declared. Apart from [`Self::apply`],
    /// whose frame would otherwise hold it.
    #[inline(never)]
    pub(super) fn apply_ctor_fields(&self, f: &mut Expr, node: Node<'f>) -> Lowering<()> {
        let head = std::mem::replace(f, Expr::Hole(Span::NOWHERE));
        let arg = self.ctor_fields(node, true)?.into_expr();
        *f = Expr::App(Box::new(head), Box::new(arg));
        Ok(())
    }

    /// An application's argument other than a `C { … }`: as anywhere else,
    /// except for a minus (`f -x`, an argument minus). Out of line and
    /// boxed, so that its callers' frames hold no argument while it
    /// recurses.
    #[inline(never)]
    pub(super) fn argument(&self, arg: Element<'f>) -> Lowering<Box<Expr>> {
        let arg = match arg {
            Element::Node(node) if node.kind() == NodeKind::Prefix => {
                if self.stack.exceeded() {
                    return Err(self.too_deep(node));
                }
                self.prefix(node, true)
            }
            arg => self.expr(arg),
        };
        Ok(Box::new(arg?))
    }

    /// `e.f`. One that starts with a field without a receiver, `.f.g`, is
    /// a method section.
    #[inline(never)]
    fn field_access(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::FieldAccess;
        let receiver = required(node.children().next(), kind, "its receiver")?;
        if section_dot(Element::Node(node)).is_some() {
            return self.method_section(node);
        }
        let field = match node.after(&Tok::Dot) {
            Some(Element::Leaf(leaf)) => name(leaf),
            _ => None,
        };
        let field = required(field, kind, "its field")?;
        Ok(Expr::Field(
            Box::new(self.expr(receiver)?),
            field,
            NodeId::fresh(),
        ))
    }

    /// `-x`, `!b` (and `¬p`, the same token), a negative numeral `-1`. As
    /// an application's `argument`, `f -x`, the minus is an argument minus.
    /// A negative numeral is one by its spacing wherever it is, as the
    /// parser reads it ([`argument_minus`]).
    #[inline(never)]
    fn prefix(&self, node: Node<'f>, argument: bool) -> Lowering<Expr> {
        let (form, start, operand) = self.prefix_parts(node, argument)?;
        prefixed(form, start, self.expr(operand))
    }

    /// `a + b`, `a && b`, `a = b` and the other binary operators; `a > b`
    /// is `b < a` and `a >= b` is `b <= a`, so goals and messages show `<`
    /// and `<=`.
    #[inline(never)]
    fn binary(&self, node: Node<'f>) -> Lowering<Expr> {
        let (lhs, op, rhs) = operation(node)?;
        let at = op.span();
        if matches!(op.tok(), Tok::Compose | Tok::ComposeForward) {
            return self.composition(node, lhs, op.tok() == &Tok::Compose, at, rhs);
        }
        let (operator, flip) =
            binary_operator(&op).ok_or(Unsupported::Missing(NodeKind::Binary, "its operator"))?;
        let rhs = self.boxed_operand(rhs, node, "its right operand")?;
        let lhs = self.boxed_operand(Some(lhs), node, "its left operand")?;
        let (lhs, rhs) = if flip { (rhs, lhs) } else { (lhs, rhs) };
        Ok(Expr::Binary(operator, lhs, rhs, at))
    }

    /// [`Self::part_or_missing`], boxed in a frame of its own, so that
    /// [`Self::binary`]'s, which stays while an operand recurses, holds no
    /// expression.
    #[inline(never)]
    fn boxed_operand(
        &self,
        part: Option<Element<'f>>,
        parent: Node<'f>,
        what: &'static str,
    ) -> Lowering<Box<Expr>> {
        Ok(Box::new(self.part_or_missing(part, parent, what)?))
    }

    /// `f ∘ g` and `f >> g` (the operands the other way round), which
    /// compose the operands' lowerings.
    #[inline(never)]
    fn composition(
        &self,
        node: Node<'f>,
        lhs: Element<'f>,
        backward: bool,
        at: Span,
        rhs: Option<Element<'f>>,
    ) -> Lowering<Expr> {
        let rhs = self.part_or_missing(rhs, node, "its right operand")?;
        let lhs = self.expr(lhs)?;
        Ok(if backward {
            compose(at, lhs, rhs)
        } else {
            compose(at, rhs, lhs)
        })
    }

    /// `a <= b < c …`: the links joined with `&&`, its middle operands
    /// bound once ([`chain`]).
    #[inline(never)]
    fn chain(&self, node: Node<'f>) -> Lowering<Expr> {
        let mut operands = Vec::new();
        let mut links = Vec::new();
        for (i, part) in node.children().enumerate() {
            if i % 2 == 0 {
                operands.push(self.expr(part)?);
                continue;
            }
            let link = match part {
                Element::Leaf(op) => match op.tok() {
                    Tok::Lt => Some((BinOp::Lt, false, op.span())),
                    Tok::Le => Some((BinOp::Le, false, op.span())),
                    Tok::Gt => Some((BinOp::Lt, true, op.span())),
                    Tok::Ge => Some((BinOp::Le, true, op.span())),
                    _ => None,
                },
                Element::Node(_) => None,
            };
            links.push(required(link, NodeKind::Chain, "an operator")?);
        }
        if operands.len() < 3 || operands.len() != links.len() + 1 {
            return Err(Unsupported::Missing(NodeKind::Chain, "an operand"));
        }
        Ok(chain(operands, &links))
    }

    /// `x in c`; `x !in c` is `!(x in c)`.
    #[inline(never)]
    fn membership(&self, node: Node<'f>) -> Lowering<Expr> {
        let (lhs, op, rhs) = operation(node)?;
        let negated = match op.tok() {
            Tok::KwIn => false,
            Tok::NotIn => true,
            _ => return Err(Unsupported::Missing(NodeKind::Membership, "`in`")),
        };
        let at = op.span();
        let rhs = self.part_or_missing(rhs, node, "its right operand")?;
        let member = Expr::Binary(BinOp::In, Box::new(self.expr(lhs)?), Box::new(rhs), at);
        Ok(if negated {
            prefix_op(true, at, member)
        } else {
            member
        })
    }

    /// `a ..< b`, `a ..= b`
    #[inline(never)]
    fn range(&self, node: Node<'f>) -> Lowering<Expr> {
        let (lhs, op, rhs) = operation(node)?;
        let at = op.span();
        let op = match op.tok() {
            Tok::DotDotLt => BinOp::Range,
            Tok::DotDotEq => BinOp::RangeThrough,
            _ => return Err(Unsupported::Missing(NodeKind::Range, "its operator")),
        };
        let rhs = self.part_or_missing(rhs, node, "its right operand")?;
        Ok(Expr::Binary(
            op,
            Box::new(self.expr(lhs)?),
            Box::new(rhs),
            at,
        ))
    }

    /// `x |> f` ([`piped`]); `x |> g ∘ f` is `(g ∘ f) x`, the composite
    /// applied to `x`, not `x` made the composition's first argument.
    #[inline(never)]
    fn pipe(&self, node: Node<'f>) -> Lowering<Expr> {
        let (lhs, _, rhs) = operation(node)?;
        let rhs = self.part_or_missing(rhs, node, "its right operand")?;
        if is_composition(&rhs) {
            return Ok(Expr::App(Box::new(rhs), Box::new(self.expr(lhs)?)));
        }
        Ok(piped(self.expr(lhs)?, rhs))
    }

    /// `A -> B`
    #[inline(never)]
    fn arrow(&self, node: Node<'f>) -> Lowering<Expr> {
        let (lhs, _, rhs) = operation(node)?;
        let rhs = self.part_or_missing(rhs, node, "its right operand")?;
        Ok(Expr::Arrow(Box::new(self.expr(lhs)?), Box::new(rhs)))
    }

    /// `p <-> q`: `Std.Iff p q`, the name at the operator.
    #[inline(never)]
    fn iff(&self, node: Node<'f>) -> Lowering<Expr> {
        let (lhs, op, rhs) = operation(node)?;
        let iff = Expr::Var(Name {
            text: "Std.Iff".into(),
            span: op.span(),
        });
        let rhs = self.part_or_missing(rhs, node, "its right operand")?;
        Ok(Expr::App(
            Box::new(Expr::App(Box::new(iff), Box::new(self.expr(lhs)?))),
            Box::new(rhs),
        ))
    }

    /// `"a${x}b${y}c"`: the pieces joined with `++`, each interpolation
    /// `Std.Show.toText e` spanning its `${…}`, empty pieces left out, all
    /// of it wrapped to span the literal, quotes included.
    #[inline(never)]
    fn interpolated(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Interpolated;
        let mut items = Vec::new();
        // The text before the next interpolation, or after the last.
        let mut text: Option<(String, Span)> = None;
        let push_text = |items: &mut Vec<Expr>, text: Option<(String, Span)>| {
            if let Some((text, span)) = text
                && !text.is_empty()
            {
                items.push(Expr::Str(text, span));
            }
        };
        for child in node.children() {
            match child {
                Element::Leaf(leaf) => match leaf.tok() {
                    Tok::StrStart(piece) | Tok::StrMid(piece) | Tok::StrEnd(piece) => {
                        push_text(&mut items, text.take());
                        text = Some((piece.clone(), leaf.span()));
                    }
                    _ => return Err(Unsupported::Missing(kind, "a piece of text")),
                },
                Element::Node(interpolation) => {
                    push_text(&mut items, text.take());
                    items.push(self.interpolation(interpolation)?);
                }
            }
        }
        push_text(&mut items, text.take());
        let mut items = items.into_iter().rev();
        let mut expr = required(items.next(), kind, "a piece")?;
        for lhs in items {
            let at = lhs.span();
            expr = Expr::Binary(BinOp::Append, Box::new(lhs), Box::new(expr), at);
        }
        Ok(Expr::Interpolated(Box::new(expr), whole(node)?))
    }

    /// `${x}` in a text: `Std.Show.toText x`.
    fn interpolation(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Interpolation;
        if node.kind() != kind {
            return Err(Unsupported::Missing(
                NodeKind::Interpolated,
                "an interpolation",
            ));
        }
        let value = required(node.after(&Tok::InterpOpen), kind, "its expression")?;
        let to_text = Expr::Var(Name {
            text: "Std.Show.toText".into(),
            span: whole(node)?,
        });
        Ok(Expr::App(Box::new(to_text), Box::new(self.expr(value)?)))
    }
}

/// What an application's argument adds: one argument, or two (`f C { r |
/// x = e }` is `f C { r | x = e }`, `C` and then the updated record).
pub(super) enum Argument {
    One(Expr),
    Two(Expr, Expr),
}

impl Argument {
    /// `C { … }` on its own: the construction, or `C` applied to the
    /// updated record.
    pub(super) fn into_expr(self) -> Expr {
        match self {
            Argument::One(expr) => expr,
            Argument::Two(f, arg) => Expr::App(Box::new(f), Box::new(arg)),
        }
    }
}

/// From a node's first token to its last.
fn whole(node: Node<'_>) -> Lowering<Span> {
    required(node.span(), node.kind(), "tokens")
}

fn whole_element(element: Element<'_>) -> Lowering<Span> {
    match element {
        Element::Leaf(leaf) => Ok(leaf.span()),
        Element::Node(node) => whole(node),
    }
}

/// The list `node` of its lowered `items`, each with the element it came
/// from. Out of line: [`Lower::list`]'s frame, which every level of a
/// nested list goes through, holds none of this.
#[inline(never)]
fn list_of<'f>(node: Node<'f>, mut items: Vec<(Element<'f>, Expr)>) -> Lowering<Expr> {
    let bracketed_range = match items.as_slice() {
        [(Element::Node(paren), Expr::Binary(BinOp::Range | BinOp::RangeThrough, ..))] => {
            paren.kind() == NodeKind::Paren
        }
        _ => false,
    };
    if bracketed_range {
        let (_, range) = items.pop().expect("one item");
        let span = range.span();
        return Ok(Expr::List(
            vec![Expr::Bracketed(Box::new(range), span)],
            whole(node)?,
        ));
    }
    Ok(Expr::List(
        items.into_iter().map(|(_, item)| item).collect(),
        whole(node)?,
    ))
}

/// The tuple `node` of its lowered `items`, out of line for the same
/// reason as [`list_of`].
#[inline(never)]
fn tuple_of(node: Node<'_>, mut items: Vec<Expr>) -> Lowering<Expr> {
    let span = whole(node)?;
    let close = required(node.leaf(&Tok::RParen), NodeKind::Tuple, "`)`")?.span();
    if items.len() < 2 {
        return Err(Unsupported::Missing(NodeKind::Tuple, "two components"));
    }
    let mut last = items.pop().expect("two components");
    bracket(&mut last);
    while let Some(first) = items.pop() {
        let s = if items.is_empty() {
            span
        } else {
            first.span().to(close)
        };
        last = Expr::Tuple(Box::new(first), Box::new(last), s);
    }
    Ok(last)
}

/// Notes on `e`, if it is a `rewrite`, that a `)` ends it
/// ([`RewriteEnd`]).
fn bracket(e: &mut Expr) {
    if let Expr::Rewrite { end, .. } = e {
        match end {
            RewriteEnd::WithoutThen { bracketed } | RewriteEnd::Then { bracketed, .. } => {
                *bracketed = true;
            }
        }
    }
}

/// A node's parts other than its own tokens in `punctuation`: the
/// components of a tuple, the items of a list.
fn items<'f>(node: Node<'f>, punctuation: &[Tok]) -> Vec<Element<'f>> {
    node.children()
        .filter(|child| !matches!(child, Element::Leaf(leaf) if punctuation.contains(leaf.tok())))
        .collect()
}

/// The operator a binary node's token stands for, and whether its operands
/// are swapped (`a > b` is `b < a`); `None` for composition and for a token
/// that isn't a binary operator. Out of line, so that [`Lower::binary`]'s
/// frame, which every level of a nested operation goes through, stays small.
#[inline(never)]
fn binary_operator(op: &Leaf<'_>) -> Option<(BinOp, bool)> {
    Some(match op.tok() {
        Tok::Plus => (BinOp::Add, false),
        Tok::Minus => (BinOp::Sub, false),
        Tok::Star => (BinOp::Mul, false),
        Tok::Slash => (BinOp::Div, false),
        Tok::Percent => (BinOp::Mod, false),
        Tok::PlusPlus => (BinOp::Append, false),
        Tok::AndAnd => (BinOp::And, false),
        Tok::OrOr => (BinOp::Or, false),
        Tok::Equals => (BinOp::Eq, false),
        Tok::NotEq => (BinOp::Ne(ne_form(op.span())), false),
        Tok::EqEq => (BinOp::EqEq, false),
        Tok::Lt => (BinOp::Lt, false),
        Tok::Le => (BinOp::Le, false),
        Tok::Gt => (BinOp::Lt, true),
        Tok::Ge => (BinOp::Le, true),
        Tok::Subset => (BinOp::Subset, false),
        Tok::Superset => (BinOp::Subset, true),
        Tok::Union => (BinOp::Union, false),
        Tok::Intersect => (BinOp::Intersect, false),
        _ => return None,
    })
}

/// A prefix node's parts: the form of its minus (`None` for `!`), its
/// operator's span and its operand. Out of line, so that [`Lower::prefix`]'s
/// frame, which every level of a nested prefix goes through, stays small.
impl<'f> Lower<'f> {
    #[inline(never)]
    fn prefix_parts(
        &self,
        node: Node<'f>,
        argument: bool,
    ) -> Lowering<(Option<NegForm>, Span, Element<'f>)> {
        let kind = NodeKind::Prefix;
        let op = required(node.own_leaves().next(), kind, "its operator")?;
        let operand = required(node.after(op.tok()), kind, "its operand")?;
        match op.tok() {
            Tok::Bang => Ok((None, op.span(), operand)),
            Tok::Minus => {
                let tokens = self.tree.tokens();
                let numeral = matches!(operand, Element::Leaf(leaf)
                if matches!(leaf.tok(), Tok::Num(_) | Tok::Float(_)))
                    && negative_numeral(tokens, op.index());
                let form = if numeral && !argument_minus(tokens, op.index()) {
                    NegForm::Operand
                } else if numeral || argument {
                    NegForm::Argument
                } else {
                    NegForm::Operand
                };
                Ok((Some(form), op.span(), operand))
            }
            _ => Err(Unsupported::Missing(kind, "its operator")),
        }
    }
}

/// `-operand` in the given form, or `!operand` without one. Out of line,
/// and given the operand as it was lowered, so that [`Lower::prefix`]'s
/// frame holds it only once.
#[inline(never)]
fn prefixed(form: Option<NegForm>, start: Span, operand: Lowering<Expr>) -> Lowering<Expr> {
    let operand = operand?;
    let Some(form) = form else {
        return Ok(prefix_op(true, start, operand));
    };
    let span = start.to(operand.span());
    Ok(Expr::Neg(Box::new(operand), span, form))
}

/// A binary operation's three parts: its left operand, its operator and
/// its right operand, if it has one.
fn operation(node: Node<'_>) -> Lowering<(Element<'_>, Leaf<'_>, Option<Element<'_>>)> {
    let mut parts = node.children();
    let lhs = required(parts.next(), node.kind(), "its left operand")?;
    let op = match parts.next() {
        Some(Element::Leaf(op)) => op,
        _ => return Err(Unsupported::Missing(node.kind(), "its operator")),
    };
    // Absent where the parser ran out after the operator (R1).
    let rhs = parts.next();
    if parts.next().is_some() {
        return Err(Unsupported::Missing(node.kind(), "one operator"));
    }
    Ok((lhs, op, rhs))
}

/// `()`
#[inline(never)]
fn unit(node: Node<'_>) -> Lowering<Expr> {
    Ok(Expr::Unit(whole(node)?))
}

/// `Type 1`
#[inline(never)]
fn universe(node: Node<'_>) -> Lowering<Expr> {
    let level = match node.after(&Tok::TypeU) {
        Some(Element::Leaf(leaf)) => match leaf.tok() {
            Tok::Num(n) => u32::try_from(n).ok(),
            _ => None,
        },
        _ => None,
    };
    let level = required(level, NodeKind::Universe, "its level")?;
    Ok(Expr::Type(level, whole(node)?))
}

/// `include "inputs/day04.txt"`
#[inline(never)]
fn include(node: Node<'_>) -> Lowering<Expr> {
    let path = match node.after(&Tok::KwInclude) {
        Some(Element::Leaf(leaf)) => match leaf.tok() {
            Tok::Str(path) => Some(path.clone()),
            _ => None,
        },
        _ => None,
    };
    let path = required(path, NodeKind::Include, "its path")?;
    Ok(Expr::Include(path, whole(node)?))
}

/// An expression of one token: a name, a literal, `_`, `?`, `Type`, `Prop`,
/// and `arithmetic`, `algebra` and `cases` without their parts.
fn leaf_expr(leaf: Leaf<'_>) -> Lowering<Expr> {
    let span = leaf.span();
    Ok(match leaf.tok() {
        Tok::Lower(_) | Tok::Upper(_) => Expr::Var(name(leaf).expect("a name")),
        Tok::Num(n) => Expr::Num(n.clone(), span),
        Tok::Float(text) => Expr::Float(text.clone(), span),
        Tok::Str(text) => Expr::Str(text.clone(), span),
        Tok::Char(c) => Expr::Char(*c, span),
        Tok::Underscore => Expr::Hole(span),
        Tok::Question => Expr::Goal(span),
        Tok::TypeU => Expr::Type(0, span),
        Tok::Prop => Expr::Prop(span),
        Tok::KwArithmetic => Expr::Omega {
            facts: Vec::new(),
            span,
        },
        Tok::KwAlgebra => Expr::Ring {
            facts: Vec::new(),
            span,
        },
        Tok::KwCases => Expr::Cases {
            targets: Vec::new(),
            body: None,
            span,
        },
        _ => return Err(Unsupported::Token),
    })
}

/// Whether `expr` can be used twice with no cost and no effect: a name or
/// a literal. Anything else (a call, a field, which may be a method) is
/// computed once.
fn is_atom(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Var(_) | Expr::Num(..) | Expr::Float(..) | Expr::Str(..) | Expr::Char(..)
    )
}

/// `a <= b < c`: `a <= b && b < c`, where a middle operand `b` that is not
/// an atom is bound once, `let %chain := b`, and `a` (if it isn't an atom
/// either) is bound before it, so the operands run in the order written. A
/// later operand is bound inside the `&&`'s right side, so it only runs when
/// the earlier links hold. A `>` link is `<` turned round, as a single one
/// is, with the links in the order written. The result is one operand of a
/// longer `&&`.
pub(crate) fn chain(operands: Vec<Expr>, links: &[(BinOp, bool, Span)]) -> Expr {
    struct Chain<'a> {
        links: &'a [(BinOp, bool, Span)],
        spans: Vec<Span>,
        last: usize,
    }
    impl Chain<'_> {
        fn name(&self, i: usize) -> Name {
            Name {
                text: format!("{CHAIN}{}", self.spans[i].start),
                span: self.spans[i],
            }
        }

        /// The links from `i - 1` on, with `left` standing for operand
        /// `i - 1`. A loop, not recursion: a chain can be longer than the
        /// stack can follow, since the parser reads it in a loop (SW-1874).
        fn go(&self, i: usize, left: Expr, operands: &mut [Option<Expr>]) -> Expr {
            // `seen[k]` stands for operand `i - 1 + k`: the operand itself
            // if it is an atom, else the name it is bound to (`bound`).
            let mut seen = vec![left];
            let mut bound: Vec<Option<Expr>> = Vec::new();
            for (j, slot) in operands.iter_mut().enumerate().take(self.last).skip(i) {
                let operand = slot.take().expect("each operand is used once");
                if is_atom(&operand) {
                    seen.push(operand);
                    bound.push(None);
                } else {
                    seen.push(Expr::Var(self.name(j)));
                    bound.push(Some(operand));
                }
            }
            let last = operands[self.last]
                .take()
                .expect("each operand is used once");
            let (op, flip, at) = self.links[self.last - 1];
            // Only operand `i - 1` can be more than an atom, and it is
            // used once, so it is moved, not cloned.
            let take_left = |seen: &mut Vec<Expr>, k: usize| {
                if k == 0 {
                    std::mem::replace(&mut seen[0], Expr::Hole(Span::NOWHERE))
                } else {
                    seen[k].clone()
                }
            };
            let left = take_left(&mut seen, self.last - i);
            let mut acc = binary(op, flip, at, left, last);
            for j in (i..self.last).rev() {
                let (op, flip, at) = self.links[j - 1];
                let right = seen[j - i + 1].clone();
                let left = take_left(&mut seen, j - i);
                let body = Expr::Binary(
                    BinOp::And,
                    Box::new(binary(op, flip, at, left, right)),
                    Box::new(acc),
                    at,
                );
                acc = match bound[j - i].take() {
                    Some(value) => self.bind(j, value, body),
                    None => body,
                };
            }
            acc
        }

        fn bind(&self, i: usize, value: Expr, body: Expr) -> Expr {
            Expr::Let {
                name: self.name(i),
                ty: None,
                // The links it binds for, so a chain's outermost `let` spans
                // the chain as written.
                span: value.span().to(body.span()),
                value: Box::new(value),
                body: Box::new(body),
            }
        }
    }
    let chain = Chain {
        links,
        spans: operands.iter().map(Expr::span).collect(),
        last: operands.len() - 1,
    };
    let mut operands: Vec<Option<Expr>> = operands.into_iter().map(Some).collect();
    let first = operands[0].take().expect("a chain has operands");
    // A chain has three operands at least, so the second is a middle.
    if is_atom(&first) || operands[1].as_ref().is_some_and(is_atom) {
        return chain.go(1, first, &mut operands);
    }
    // Both ends of the first link perform, `a` first.
    let rest = chain.go(1, Expr::Var(chain.name(0)), &mut operands);
    chain.bind(0, first, rest)
}

/// `lhs op rhs`, or with `flip` `rhs op lhs`. Out of line, so the recursive
/// parsing functions keep small stack frames (nesting depth is bounded by
/// stack use).
#[inline(never)]
pub(crate) fn binary(op: BinOp, flip: bool, at: Span, lhs: Expr, rhs: Expr) -> Expr {
    if flip {
        Expr::Binary(op, Box::new(rhs), Box::new(lhs), at)
    } else {
        Expr::Binary(op, Box::new(lhs), Box::new(rhs), at)
    }
}

/// `-operand`, or with `bang` `!operand`, which is `Std.Bool.not operand`.
#[inline(never)]
pub(crate) fn prefix_op(bang: bool, start: Span, operand: Expr) -> Expr {
    if bang {
        let not = Expr::Var(Name {
            text: "Std.Bool.not".into(),
            span: start,
        });
        return Expr::App(Box::new(not), Box::new(operand));
    }
    let span = start.to(operand.span());
    Expr::Neg(Box::new(operand), span, NegForm::Operand)
}

/// `lhs |> rhs`; when `rhs` is a method section, the call it stands for on
/// `lhs`: `xs |> .drop 1` is `xs.drop 1`, with no function in between.
#[inline(never)]
pub(crate) fn piped(lhs: Expr, mut rhs: Expr) -> Expr {
    let Expr::Lam(names, body, _) = &mut rhs else {
        return Expr::Pipe(Box::new(lhs), Box::new(rhs));
    };
    if names.len() != 1 || names[0].text != SECTION || !leads_with_section(body) {
        return Expr::Pipe(Box::new(lhs), Box::new(rhs));
    }
    let mut body = std::mem::replace(&mut **body, Expr::Hole(Span::NOWHERE));
    fill_receiver(&mut body, lhs);
    body
}

/// The tokens a recovered syntax error skipped, as a missing expression
/// over them.
#[inline(never)]
fn skipped(node: Node<'_>) -> Lowering<Expr> {
    Ok(Expr::Missing(whole(node)?))
}

#[cfg(test)]
mod tests {
    use super::super::Lower;
    use crate::SourceMap;
    use crate::lower::coverage::report;
    use crate::tree::NodeKind;

    /// Each expression kind, in the forms whose lowering depends
    /// on where they are or on spacing, lowers whole.
    #[test]
    fn expressions_lower() {
        let bodies = [
            "(x)",
            "(f a) b",
            "((f a)) b",
            "(f a).g b",
            "(f)() x",
            "(!x) y",
            "()",
            "f()",
            "x.f().g",
            "f () x",
            "f (x := 1) [y := 2] [decreasing := h]",
            "p.a.b",
            "a + b * c - d / e % f ++ g ++ h",
            "a = b && c != d || e == f && g < h",
            "a > b && a >= b && a ≤ b",
            "-x + -f y",
            "!b && ¬p",
            "-1.abs + f -1 -x !y",
            "f (-x) [-1]",
            "x ∈ xs && y ∉ ys && z !in zs",
            "a ⊆ b ∧ c ++ d ⊇ e",
            "x ∈ a ∪ b ∩ c ∧ a ∩ b ⊆ a ∪ b",
            "0 ..< n ++ (1 ..= m)",
            "[(0 ..< n)]",
            "[(0 ..< n),]",
            "xs |> f a |> g",
            "Nat -> List Nat -> Type 1",
            "(x : Nat)",
            "p ↔ q && r",
            "a ≤ b < c",
            "f a ≤ g b < h c ≤ d",
            "a > f b >= c",
            "\"a${x}b${f y}\"",
            "\"${x}\"",
            "\"${x}${y}c\"",
            "(a, b, c)",
            "(a, (b, c), d,)",
            "{ x = 1, y }",
            "{ r | x = 1, y, }",
            "{}",
            "C { x = 1 }",
            "C { r | x = 1 }",
            "C { x = 1 }.x",
            "f C { x = 1 } D { r | y }",
            "[1, ..xs, 3]",
            "[]",
            "include \"x.txt\"",
            "arithmetic",
        ];
        let text: String = bodies
            .iter()
            .enumerate()
            .map(|(i, body)| format!("test \"{i}\" := {body}\n"))
            .collect();
        let report = report(&text);
        assert_eq!(report.errors, []);
        assert_eq!(report.unsupported, []);
        assert_eq!(report.lowered, vec![NodeKind::Test; bodies.len()]);
        assert_eq!(report.expressions.unsupported, []);
        assert_eq!(report.expressions.lowered, bodies.len());
    }

    /// An expression nested as deeply as the parser can parse it lowers
    /// within the same stack, so the lowering never reports `E-RESOURCE`
    /// where the parser didn't: the parser may use half the stack, and the
    /// lowering needs at most about 80% of it at the parser's deepest
    /// (SW-3213), so an inlining choice that grows a frame much is caught
    /// here (in release builds, `node_expr` once grew from 96 to 816 bytes
    /// when the compiler inlined a kind's function into it). One level
    /// deeper, the parser's `E-RESOURCE` fails the declaration, which the
    /// lowering gives as failed.
    #[test]
    fn deep_nesting_lowers_within_the_parsers_stack() {
        /// How much deeper than the parser's deepest each shape must lower.
        const MARGIN_PERCENT: usize = 15;
        let shapes: [(&str, &str); 8] = [
            ("(", ")"),
            ("f (", ")"),
            ("-(1 + ", ")"),
            ("[(a, ", ")]"),
            ("(x => ", ")"),
            ("(if a then b else ", ")"),
            ("(∀ n => ", ")"),
            ("(.f ", ")"),
        ];
        let nested = |(open, close): (&str, &str), depth: usize| {
            format!(
                "test \"deep\" := {}0{}\n",
                open.repeat(depth),
                close.repeat(depth)
            )
        };
        let parses = |text: &str| {
            let file = SourceMap::new().next_id();
            crate::parser::parse_with_tree(file, text, crate::DEFAULT_STACK)
                .0
                .is_empty()
        };
        // A thread of its own, with room for the trees' `Drop`, which
        // recurses without a limit.
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                for shape in shapes {
                    // The deepest nesting that parses: debug builds' frames
                    // are much larger than release builds'.
                    let (mut deep, mut too_deep) = (1, 40_000);
                    assert!(parses(&nested(shape, deep)) && !parses(&nested(shape, too_deep)));
                    while too_deep - deep > 1 {
                        let middle = (deep + too_deep) / 2;
                        if parses(&nested(shape, middle)) {
                            deep = middle;
                        } else {
                            too_deep = middle;
                        }
                    }
                    for (depth, kind) in [(deep, NodeKind::Test), (too_deep, NodeKind::Error)] {
                        let report = report(&nested(shape, depth));
                        assert_eq!(
                            report.errors.is_empty(),
                            depth == deep,
                            "{shape:?} at {depth}"
                        );
                        assert_eq!(report.unsupported, [], "{shape:?} at {depth}");
                        assert_eq!(report.lowered, [kind], "{shape:?} at {depth}");
                    }
                    let text = nested(shape, deep);
                    let file = SourceMap::new().next_id();
                    let (_, errors, tree) =
                        crate::parse_module_and_tree(file, &text, crate::DEFAULT_STACK);
                    let root = tree.decls().next().expect("a declaration");
                    let lowered = Lower::new(&tree, &text, file, &errors)
                        .with_stack(crate::DEFAULT_STACK)
                        .decl(root);
                    assert!(lowered.is_ok(), "{shape:?} at {deep}: {lowered:?}");
                    // And with room to spare: builds differ in how much room
                    // the parser gets (inlining, codegen units), so lowering
                    // has to fit in the same budget where the parser, given
                    // a good deal more, nests deeper (SW-6853).
                    let beyond = deep + deep * MARGIN_PERCENT / 100;
                    let text = nested(shape, beyond);
                    let file = SourceMap::new().next_id();
                    let (_, errors, tree) =
                        crate::parse_module_and_tree(file, &text, 4 * crate::DEFAULT_STACK);
                    assert_eq!(errors, [], "{shape:?} at {beyond}");
                    let root = tree.decls().next().expect("a declaration");
                    let lowered = Lower::new(&tree, &text, file, &errors)
                        .with_stack(crate::DEFAULT_STACK)
                        .decl(root);
                    assert!(lowered.is_ok(), "{shape:?} at {beyond}: {lowered:?}");
                }
            })
            .expect("a thread")
            .join()
            .expect("no failure");
    }
}
