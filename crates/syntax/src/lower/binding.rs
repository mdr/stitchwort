//! Binding: a block's lines (`let`, local definitions, sequences), the
//! expression `let`, lambdas and their pattern parameters, `forall` and
//! `exists`, `if`, and clause lambdas (`match | …`, `match some | …`,
//! `matches | …`), and the expansions they hold ([`bind_let`], [`lines`],
//! [`lambda_of`], [`forall_of`], [`exists_chain`], [`clause_lambda_of`]).

use crate::Span;
use crate::ast::{
    Alt, BIND, BIND_OK, BIND_SOME, BinOp, Expr, LocalDef, MatchKind, Mode, Name, Pattern, Scrutinee,
};
use crate::lexer::Tok;
use crate::tree::{Element, Leaf, Node, NodeKind};

use super::access::{at_most, required};
use super::decls::name;
use super::definitions::last_token;
use super::header::Param;
use super::repeats::{RepeatPlace, no_repeat};
use super::{Lower, Lowering, Unsupported};

/// One line of a block.
pub(crate) enum Stmt {
    Let(Name, Option<Expr>, Expr, Span),
    /// `let (a, b) = e`: a pattern binding, desugared to a `match` in `block`.
    LetPattern(Pattern, Option<Expr>, Expr, Span),
    /// `let p <- e`: the rest of the block, a function of what `e` holds
    /// ([`bind_let`]); the span is the arrow's.
    Bind(Pattern, Expr, Span),
    /// A local `def` or `theorem`; the span is where it starts.
    Def(LocalDef, Span),
    /// `if c then e` with no `else`: its binder, condition and branch, and
    /// the line's span ([`Expr::IfLine`]).
    IfLine(Option<Name>, Expr, Expr, Span),
    /// `let p := e else x`: the `let` (a `Let` or `LetPattern`), the span
    /// of the `else`, and `x` ([`MatchKind::LetElse`]).
    LetElse(Box<Stmt>, Span, Expr),
    Expr(Expr),
}

/// `e.flatMap (p => rest)` for `let p <- e` and `rest`, its method named by
/// a [`BIND`] marker at the arrow, or `e.map (p => r)` when `rest` is
/// `Some r` or `Ok r`, so the term is the one usually written by hand.
fn bind_arrow(pattern: Pattern, value: Expr, arrow: Span, mut rest: Expr) -> Expr {
    let wrapped = match &rest {
        Expr::App(head, _) => match &**head {
            Expr::Var(n) if n.text == "Some" => Some(BIND_SOME),
            Expr::Var(n) if n.text == "Ok" => Some(BIND_OK),
            _ => None,
        },
        _ => None,
    };
    let (marker, body) = match (wrapped, &mut rest) {
        (Some(marker), Expr::App(_, r)) => {
            let r = std::mem::replace(&mut **r, Expr::Prop(Span::NOWHERE));
            (marker, r)
        }
        _ => (BIND, rest),
    };
    let start = pattern.span();
    let end = body.span();
    let param = match &pattern {
        Pattern::Var(name) => LamParam::Plain(name.clone(), None),
        Pattern::Wildcard(span) => LamParam::Plain(
            Name {
                text: "_".to_string(),
                span: *span,
            },
            None,
        ),
        _ => LamParam::Plain(
            Name {
                text: "%arg0".to_string(),
                span: pattern.span(),
            },
            Some(pattern),
        ),
    };
    let function = lambda_of(vec![param], body, start, end);
    let method = Name {
        text: marker.to_string(),
        span: arrow,
    };
    Expr::App(
        Box::new(Expr::Field(
            Box::new(value),
            method,
            crate::ast::NodeId::fresh(),
        )),
        Box::new(function),
    )
}

/// `let p := e` followed by `rest`: the `Let` (or, for a pattern, the
/// one-alternative `match`) that a block's `let` line and an expression
/// `let` both make.
pub(crate) fn bind_let(stmt: Stmt, rest: Expr) -> Expr {
    match stmt {
        Stmt::Bind(pattern, value, arrow) => bind_arrow(pattern, value, arrow, rest),
        Stmt::LetPattern(pattern, ty, value, span) => {
            let expr = match ty {
                Some(ty) => {
                    let ann_span = value.span().to(ty.span());
                    Expr::Ann(Box::new(value), Box::new(ty), ann_span)
                }
                None => value,
            };
            let alt_span = pattern.span().to(rest.span());
            let span = span.to(rest.span());
            Expr::Match {
                scrutinees: vec![Scrutinee { name: None, expr }],
                alts: vec![Alt {
                    guard: None,
                    patterns: vec![pattern],
                    body: Some(rest),
                    span: alt_span,
                }],
                span,
                kind: MatchKind::Let,
            }
        }
        Stmt::Let(name, ty, value, span) => Expr::Let {
            span: span.to(rest.span()),
            name,
            ty: ty.map(Box::new),
            value: Box::new(value),
            body: Box::new(rest),
        },
        _ => unreachable!("bind_let takes a `let`"),
    }
}

/// `let p := e else x` followed by `rest`: `match e with | p => rest | _ =>
/// x`, the `_` at the `else`, whose span is `keyword`.
fn let_else(stmt: Stmt, keyword: Span, otherwise: Expr, rest: Expr) -> Expr {
    let (pattern, ty, value, span) = match stmt {
        Stmt::Let(name, ty, value, span) => (Pattern::Var(name), ty, value, span),
        Stmt::LetPattern(pattern, ty, value, span) => (pattern, ty, value, span),
        _ => unreachable!("an `else` follows a `let p := e`"),
    };
    let expr = match ty {
        Some(ty) => {
            let ann_span = value.span().to(ty.span());
            Expr::Ann(Box::new(value), Box::new(ty), ann_span)
        }
        None => value,
    };
    let end = rest.span();
    let first = Alt {
        guard: None,
        span: pattern.span().to(end),
        patterns: vec![pattern],
        body: Some(rest),
    };
    let second = Alt {
        guard: None,
        span: keyword.to(otherwise.span()),
        patterns: vec![Pattern::Wildcard(keyword)],
        body: Some(otherwise),
    };
    Expr::Match {
        scrutinees: vec![Scrutinee { name: None, expr }],
        alts: vec![first, second],
        span: span.to(end),
        kind: MatchKind::LetElse,
    }
}

/// A block's lines before its last, `stmts`, in front of the last, `rest`:
/// nested `Let`s (or one-alternative `match`es), `Seq`s and `LocalDefs`,
/// each spanning to the block's end. Consecutive local definitions are one
/// `LocalDefs`, so they can call each other.
pub(crate) fn lines(stmts: Vec<Stmt>, mut rest: Expr) -> Expr {
    // Whether `rest` is a `LocalDefs` made from the line after this one,
    // which another local definition joins.
    let mut grouping = false;
    for stmt in stmts.into_iter().rev() {
        let was_grouping = std::mem::replace(&mut grouping, false);
        rest = match stmt {
            Stmt::Def(def, span) => {
                grouping = true;
                if was_grouping
                    && let Expr::LocalDefs {
                        defs, span: end, ..
                    } = &mut rest
                {
                    defs.insert(0, def);
                    *end = span.to(*end);
                    rest
                } else {
                    Expr::LocalDefs {
                        defs: vec![def],
                        span: span.to(rest.span()),
                        body: Box::new(rest),
                    }
                }
            }
            stmt @ (Stmt::LetPattern(..) | Stmt::Let(..) | Stmt::Bind(..)) => bind_let(stmt, rest),
            Stmt::Expr(e) => Expr::Seq(Box::new(e), Box::new(rest)),
            Stmt::LetElse(stmt, keyword, otherwise) => let_else(*stmt, keyword, otherwise, rest),
            Stmt::IfLine(binder, cond, then, line) => Expr::IfLine {
                binder,
                cond: Box::new(cond),
                then: Box::new(then),
                span: line.to(rest.span()),
                rest: Box::new(rest),
                line,
            },
        };
    }
    rest
}

/// The span of `((a, b))`: a tuple pattern with a pair of brackets of its
/// own around its own, which `(a, b)` says without.
fn bracketed_tuple(node: Node<'_>) -> Option<Span> {
    if node.kind() != NodeKind::PatternParen {
        return None;
    }
    match node.after(&Tok::LParen) {
        Some(Element::Node(inner)) if inner.kind() == NodeKind::PatternTuple => node.span(),
        _ => None,
    }
}

/// A lambda parameter: a name (with the pattern it stands for, if it was
/// written as one), or a name with a written type and its mode.
pub(crate) enum LamParam {
    Plain(Name, Option<Pattern>),
    Typed(Name, Mode, Expr),
    /// `(pattern: A)`: a pattern with a written type, an explicit parameter
    /// of that type taken apart by the pattern.
    TypedPattern(Name, Pattern, Expr),
}

/// The lambda with parameters `params` and body `body`, written from
/// `start` (its first parameter) to `end` (its last token). Parameters
/// written as patterns are named `%arg<i>` and taken apart by a
/// one-alternative `match` around the body.
pub(crate) fn lambda_of(params: Vec<LamParam>, body: Expr, start: Span, end: Span) -> Expr {
    let span = start.to(end);
    let mut scrutinees = Vec::new();
    let mut patterns = Vec::new();
    for param in &params {
        if let LamParam::Plain(name, Some(pattern)) | LamParam::TypedPattern(name, pattern, _) =
            param
        {
            scrutinees.push(Scrutinee {
                name: None,
                expr: Expr::Var(name.clone()),
            });
            patterns.push(pattern.clone());
        }
    }
    let mut result = if patterns.is_empty() {
        body
    } else {
        let alt_span = patterns[0].span().to(end);
        Expr::Match {
            scrutinees,
            alts: vec![Alt {
                guard: None,
                patterns,
                body: Some(body),
                span: alt_span,
            }],
            span,
            kind: MatchKind::Lambda,
        }
    };
    // Build from the last parameter outwards: a run of untyped ones is
    // one `Lam`, and each typed one is a `TypedLam`.
    let mut run: Vec<Name> = Vec::new();
    for param in params.into_iter().rev() {
        match param {
            LamParam::Plain(name, _) => run.push(name),
            LamParam::Typed(name, mode, ty) => {
                if !run.is_empty() {
                    run.reverse();
                    result = Expr::Lam(std::mem::take(&mut run), Box::new(result), span);
                }
                result = Expr::TypedLam(name, mode, Box::new(ty), Box::new(result), span);
            }
            LamParam::TypedPattern(name, _, ty) => {
                if !run.is_empty() {
                    run.reverse();
                    result = Expr::Lam(std::mem::take(&mut run), Box::new(result), span);
                }
                let ty = Box::new(ty);
                result = Expr::TypedLam(name, Mode::Explicit, ty, Box::new(result), span);
            }
        }
    }
    if !run.is_empty() {
        run.reverse();
        result = Expr::Lam(run, Box::new(result), span);
    }
    result
}

/// One group of a `forall`'s parameters: its names, whether it's implicit,
/// whether it's `auto`, and its type; and for a bounded binder, `(x ∈ c)`,
/// the `∈`'s span and the range `c`.
pub(crate) type ForallGroup = (Vec<Name>, bool, bool, Expr, Option<(Span, Expr)>);

/// `forall` at `keyword` with parameter groups `groups`, from the keyword
/// to `end` (the whole body as written, its closing brackets too): a
/// function type for each name of each group, every one spanning the whole
/// `forall`. A bounded name's premise follows it: `∀ (x ∈ c) => P` is `∀ (x:
/// _) => x ∈ c → P` (D3841).
#[inline(never)]
pub(crate) fn forall_of(
    groups: Vec<ForallGroup>,
    mut body: Expr,
    end: Span,
    keyword: Span,
) -> Expr {
    let span = keyword.to(end);
    for (names, implicit, auto, dom, bound) in groups.into_iter().rev() {
        for name in names.into_iter().rev() {
            if let Some((at, range)) = &bound {
                body = Expr::Arrow(Box::new(member(&name, *at, range.clone())), Box::new(body));
            }
            body = Expr::Pi {
                name,
                implicit,
                auto,
                dom: Box::new(dom.clone()),
                cod: Box::new(body),
                span,
            };
        }
    }
    body
}

/// `x ∈ range`, the premise of a bounded binder named `name`, its `∈` at
/// `at`. The variable's span is the binder's name, so errors land on it.
fn member(name: &Name, at: Span, range: Expr) -> Expr {
    Expr::Binary(
        BinOp::In,
        Box::new(Expr::Var(name.clone())),
        Box::new(range),
        at,
    )
}

/// One bounded binder of an `∃`, each name `∃ (x: _) => x ∈ c ∧ body`
/// (D3841), from the binder's first token `start` to `end` (the whole body
/// as written); with a written type, the lambda is typed.
fn exists_bounded(keyword: Span, start: Span, bounded: Bounded, mut body: Expr, end: Span) -> Expr {
    let (vars, at, range) = bounded;
    for (name, ty) in vars.into_iter().rev() {
        let premise = member(&name, at, range.clone());
        let inner = Expr::Binary(BinOp::And, Box::new(premise), Box::new(body), at);
        let span = start.to(end);
        let lambda = match ty {
            Some(ty) => Expr::TypedLam(name, Mode::Explicit, Box::new(ty), Box::new(inner), span),
            None => Expr::Lam(vec![name], Box::new(inner), span),
        };
        body = exists_chain(keyword, lambda, span);
    }
    body
}

/// A bounded binder's names, each with its written type if any, the
/// `∈`'s span, and the range.
type Bounded = (Vec<(Name, Option<Expr>)>, Span, Expr);

/// A clause lambda's alternatives `alts` as the lambda over a `match` on
/// its parameters, `%arg0` and on, named at its keyword `keyword`; written
/// from `start` to `end`. `match some` and `matches` end with an
/// alternative for every other value, `None` or `False`, which has no place
/// in the source: its span is empty, at the end of the construct.
pub(crate) fn clause_lambda_of(
    kind: MatchKind,
    mut alts: Vec<Alt>,
    keyword: Span,
    start: Span,
    end: Span,
) -> Expr {
    let arity = alts[0].patterns.len();
    if kind != MatchKind::Clause {
        let rest = if kind == MatchKind::ClauseSome {
            "Std.Option.None"
        } else {
            "Std.Bool.False"
        };
        alts.push(Alt {
            patterns: vec![Pattern::Wildcard(keyword); arity],
            guard: None,
            body: Some(library_var(rest, Span::point(keyword.file, keyword.start))),
            span: Span::point(end.file, end.end),
        });
    }
    let span = start.to(end);
    let names: Vec<Name> = (0..arity)
        .map(|i| Name {
            text: format!("%arg{i}"),
            span: keyword,
        })
        .collect();
    let scrutinees = names
        .iter()
        .map(|name| Scrutinee {
            name: None,
            expr: Expr::Var(name.clone()),
        })
        .collect();
    let matched = Expr::Match {
        scrutinees,
        alts,
        span,
        kind,
    };
    Expr::Lam(names, Box::new(matched), span)
}

/// The body of a `match some` alternative, `body`, which the alternative
/// at `bar` gives as `Some body`.
pub(crate) fn clause_some(body: Expr, bar: Span) -> Expr {
    let some = library_var("Std.Option.Some", Span::point(bar.file, body.span().start));
    Expr::App(Box::new(some), Box::new(body))
}

/// The body of a `matches` alternative written without one, at `bar`:
/// `True`.
pub(crate) fn clause_true(bar: Span) -> Expr {
    library_var("Std.Bool.True", Span::point(bar.file, bar.start))
}

/// `Exists _ (x => body)` for each parameter of `lambda`, the lambda after
/// `exists` at `keyword`: its layers are those whose span is `outer` (a
/// lambda in the body has a span of its own).
pub(crate) fn exists_chain(keyword: Span, lambda: Expr, outer: Span) -> Expr {
    let wrap = |param: Expr| {
        let exists = Expr::Var(Name {
            text: "Std.Exists".into(),
            span: keyword,
        });
        let applied = Expr::App(Box::new(exists), Box::new(Expr::Hole(keyword)));
        Expr::App(Box::new(applied), Box::new(param))
    };
    let mut lambda = lambda;
    let take = |b: &mut Box<Expr>| std::mem::replace(&mut **b, Expr::Prop(Span::NOWHERE));
    match &mut lambda {
        Expr::TypedLam(_, _, _, body, span) if *span == outer => {
            let inner = exists_chain(keyword, take(body), outer);
            **body = inner;
            wrap(lambda)
        }
        Expr::Lam(names, body, span) if *span == outer => {
            let span = *span;
            let mut inner = exists_chain(keyword, take(body), outer);
            let mut names = std::mem::take(names);
            while names.len() > 1 {
                let last = names.pop().expect("more than one");
                inner = wrap(Expr::Lam(vec![last], Box::new(inner), span));
            }
            wrap(Expr::Lam(names, Box::new(inner), span))
        }
        _ => lambda,
    }
}

/// A reference to a library name the compiler writes into a desugaring. Its
/// span is empty, which is how the elaborator tells it from one written.
pub(crate) fn library_var(path: &str, span: Span) -> Expr {
    Expr::Var(Name {
        text: path.into(),
        span,
    })
}

impl<'f> Lower<'f> {
    /// A block of more than one line: its lines before the last in front of
    /// the last ([`lines`]).
    #[inline(never)]
    pub(super) fn block(&self, node: Node<'f>) -> Lowering<Expr> {
        // A loop, not an iterator, and each line pushed where it stays: a
        // `match` in a block's last line, itself in an arm's block, and so
        // on, stands on these frames a level (SW-9231).
        let mut stmts = Vec::new();
        for line in node.children() {
            self.statement(line, &mut stmts)?;
        }
        let rest = match stmts.pop() {
            Some(Stmt::Expr(rest)) => rest,
            _ => return Err(Unsupported::Missing(NodeKind::Block, "an expression last")),
        };
        Ok(lines(stmts, rest))
    }

    /// One line of a block, pushed to `stmts`.
    #[inline(never)]
    fn statement(&self, line: Element<'f>, stmts: &mut Vec<Stmt>) -> Lowering<()> {
        use NodeKind::{Def, IfLine, Let, LetElse, Theorem};
        if let Element::Node(node) = line
            && matches!(node.kind(), Let | Def | Theorem | IfLine | LetElse)
        {
            return self.not_an_expression(node, stmts);
        }
        let expr = self.expr(line)?;
        stmts.push(Stmt::Expr(expr));
        Ok(())
    }

    /// [`Self::statement`] for a line that is no expression.
    #[inline(never)]
    fn not_an_expression(&self, node: Node<'f>, stmts: &mut Vec<Stmt>) -> Lowering<()> {
        stmts.push(match node.kind() {
            NodeKind::Let => self.let_line(node)?,
            NodeKind::IfLine => self.if_line(node)?,
            NodeKind::LetElse => self.let_else(node)?,
            _ => self.local_def(node)?,
        });
        Ok(())
    }

    /// A local `def` or `theorem`: a definition as at top level, which
    /// starts at its keyword, after any attributes.
    fn local_def(&self, node: Node<'f>) -> Lowering<Stmt> {
        let keyword = node
            .own_leaves()
            .find(|leaf| matches!(leaf.tok(), Tok::KwDef | Tok::KwTheorem));
        let keyword = required(keyword, node.kind(), "`def` or `theorem`")?;
        let mut decls = self.definition(node)?.into_iter();
        let signature = required(decls.next(), node.kind(), "its signature")?;
        let def = LocalDef {
            signature,
            equations: decls.collect(),
        };
        Ok(Stmt::Def(def, keyword.span()))
    }

    /// `let p := e`, `let p : T := e`, or `let p <- e`.
    pub(super) fn let_line(&self, node: Node<'f>) -> Lowering<Stmt> {
        let kind = NodeKind::Let;
        let keyword = required(node.first_leaf_is(&Tok::KwLet), kind, "`let`")?;
        let pattern = required(node.after(&Tok::KwLet), kind, "its pattern")?;
        let pattern = self.pattern(pattern)?;
        no_repeat(std::slice::from_ref(&pattern), RepeatPlace::Let)?;
        // The arrow is the `let`'s own `<` and `-`, or `←`: a `<` in a type
        // or a value is inside a node of its own.
        let arrow = match (node.leaf(&Tok::LeftArrow), node.leaf(&Tok::Lt)) {
            (Some(arrow), _) => Some((arrow.span(), Tok::LeftArrow)),
            (None, Some(lt)) => {
                let minus = required(node.leaf(&Tok::Minus), kind, "the `-` of `<-`")?;
                Some((lt.span().to(minus.span()), Tok::Minus))
            }
            (None, None) => None,
        };
        if let Some((span, last)) = arrow {
            let value = required(node.after(&last), kind, "its value")?;
            return Ok(Stmt::Bind(pattern, self.expr(value)?, span));
        }
        let ty = match node.leaf(&Tok::Colon) {
            Some(_) => {
                let ty = required(node.after(&Tok::Colon), kind, "its type")?;
                Some(self.expr(ty)?)
            }
            None => None,
        };
        let value = required(node.after(&Tok::ColonEq), kind, "its value")?;
        let value = self.expr(value)?;
        Ok(match pattern {
            Pattern::Var(ref name) => Stmt::Let(name.clone(), ty, value, keyword.span()),
            pattern => Stmt::LetPattern(pattern, ty, value, keyword.span()),
        })
    }

    /// `let p := e else x`, a block's line.
    fn let_else(&self, node: Node<'f>) -> Lowering<Stmt> {
        let kind = NodeKind::LetElse;
        at_most(node, 3)?;
        let line = required(node.child(NodeKind::Let), kind, "its `let`")?;
        let keyword = required(node.leaf(&Tok::KwElse), kind, "`else`")?;
        let otherwise = required(node.after(&Tok::KwElse), kind, "its value")?;
        Ok(Stmt::LetElse(
            Box::new(self.let_line(line)?),
            keyword.span(),
            self.expr(otherwise)?,
        ))
    }

    /// `let x := e; body`: the same tree as a block's `let` line and the
    /// lines after it.
    #[inline(never)]
    pub(super) fn let_expr(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::LetExpr;
        at_most(node, 3)?;
        let line = required(node.child(NodeKind::Let), kind, "its `let`")?;
        let stmt = self.let_line(line)?;
        let body = required(node.after(&Tok::Semi), kind, "its body")?;
        Ok(bind_let(stmt, self.expr(body)?))
    }

    /// `a; b`
    #[inline(never)]
    pub(super) fn seq(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Seq;
        at_most(node, 3)?;
        let first = required(node.children().next(), kind, "its first expression")?;
        let rest = required(node.after(&Tok::Semi), kind, "its rest")?;
        Ok(Expr::Seq(
            Box::new(self.expr(first)?),
            Box::new(self.expr(rest)?),
        ))
    }

    /// `x (a, b) [t: Type] => e` ([`lambda_of`]).
    #[inline(never)]
    pub(super) fn lambda(&self, node: Node<'f>) -> Lowering<Expr> {
        self.lambda_parts(node, node.children())
    }

    /// The lambda whose parameters, `=>` and body are `parts`, the rest of
    /// `node`'s children: all of a `Lambda`'s, or an `Exists`'s after its
    /// keyword.
    fn lambda_parts(
        &self,
        node: Node<'f>,
        mut parts: impl Iterator<Item = Element<'f>>,
    ) -> Lowering<Expr> {
        let kind = node.kind();
        let mut params: Vec<LamParam> = Vec::new();
        let mut start = None;
        let body = loop {
            let part = required(parts.next(), kind, "`=>` and its body")?;
            start.get_or_insert(first_token(part)?);
            if matches!(part, Element::Leaf(leaf) if *leaf.tok() == Tok::FatArrow) {
                break required(parts.next(), kind, "its body")?;
            }
            self.lambda_param(kind, part, &mut params)?;
        };
        if params.is_empty() {
            return Err(Unsupported::Missing(kind, "a parameter"));
        }
        no_repeated_params(&params)?;
        let start = required(start, kind, "a parameter")?;
        let end = required(last_token(node), kind, "tokens")?;
        Ok(lambda_of(params, self.expr(body)?, start, end))
    }

    /// One parameter `part` of a lambda (or an `∃`, its `kind`), pushed to
    /// `params`: a name, `_`, a typed group, or a pattern.
    fn lambda_param(
        &self,
        kind: NodeKind,
        part: Element<'f>,
        params: &mut Vec<LamParam>,
    ) -> Lowering<()> {
        match part {
            Element::Leaf(leaf) => match leaf.tok() {
                Tok::FatArrow => return Err(Unsupported::Missing(kind, "a parameter")),
                Tok::Underscore => {
                    let name = Name {
                        text: "_".to_string(),
                        span: leaf.span(),
                    };
                    params.push(LamParam::Plain(name, None));
                }
                _ => {
                    let name = required(name(leaf), kind, "a parameter")?;
                    params.push(LamParam::Plain(name, None));
                }
            },
            Element::Node(param) if param.kind() == NodeKind::LambdaParam => {
                let Param::Named {
                    names,
                    ty,
                    implicit,
                    auto,
                    ..
                } = self.param(param)?
                else {
                    return Err(Unsupported::Missing(kind, "a named parameter"));
                };
                let mode = match (implicit, auto) {
                    (false, _) => Mode::Explicit,
                    (true, false) => Mode::Implicit,
                    (true, true) => Mode::Auto,
                };
                for name in names {
                    params.push(LamParam::Typed(name, mode, ty.clone()));
                }
            }
            // `((a, b): A)`: a pattern with a written type.
            Element::Node(typed) if typed.kind() == NodeKind::PatternTyped => {
                let (pattern, ty) = self.pattern_typed(typed)?;
                let name = Name {
                    text: format!("%arg{}", params.len()),
                    span: pattern.span(),
                };
                params.push(LamParam::TypedPattern(name, pattern, ty));
            }
            Element::Node(_) => match self.pattern(part)? {
                Pattern::Var(ref name) => params.push(LamParam::Plain(name.clone(), None)),
                pattern => {
                    // The hidden parameter's span is the brackets' of a tuple
                    // pattern written `((a, b))`, wider than the pattern's own, which
                    // is how the lint `lambda-brackets` finds the redundant pair.
                    let bracketed = match part {
                        Element::Node(node) => bracketed_tuple(node),
                        Element::Leaf(_) => None,
                    };
                    let name = Name {
                        text: format!("%arg{}", params.len()),
                        span: bracketed.unwrap_or_else(|| pattern.span()),
                    };
                    params.push(LamParam::Plain(name, Some(pattern)));
                }
            },
        }
        Ok(())
    }

    /// `exists (x: T) => P`: `Exists T ((x: T) => P)`, a layer for each
    /// parameter ([`exists_chain`]).
    #[inline(never)]
    pub(super) fn exists(&self, node: Node<'f>) -> Lowering<Expr> {
        let mut parts = node.children();
        let keyword = match parts.next() {
            Some(Element::Leaf(leaf)) if *leaf.tok() == Tok::KwExists => leaf.span(),
            _ => return Err(Unsupported::Missing(NodeKind::Exists, "`exists`")),
        };
        let bounded =
            |el: &Element<'f>| matches!(el, Element::Node(n) if n.kind() == NodeKind::BoundedParam);
        if !node.children().any(|el| bounded(&el)) {
            let lambda = self.lambda_parts(node, parts)?;
            let outer = lambda.span();
            return Ok(exists_chain(keyword, lambda, outer));
        }
        // Runs of ordinary parameters, each its own lambda, between the
        // bounded binders, built from the body outwards.
        let mut layers: Vec<Vec<Element<'f>>> = Vec::new();
        let body = loop {
            let part = required(parts.next(), NodeKind::Exists, "`=>` and its body")?;
            if matches!(part, Element::Leaf(leaf) if *leaf.tok() == Tok::FatArrow) {
                break required(parts.next(), NodeKind::Exists, "its body")?;
            }
            match layers.last_mut() {
                Some(run) if !bounded(&part) && !bounded(&run[0]) => run.push(part),
                _ => layers.push(vec![part]),
            }
        };
        let body_end = element_span(body)?;
        let mut body = self.expr(body)?;
        for layer in layers.into_iter().rev() {
            let start = first_token(layer[0])?;
            body = match layer[0] {
                Element::Node(param) if param.kind() == NodeKind::BoundedParam => {
                    exists_bounded(keyword, start, self.bounded(param)?, body, body_end)
                }
                _ => {
                    let mut params = Vec::new();
                    for &part in &layer {
                        self.lambda_param(NodeKind::Exists, part, &mut params)?;
                    }
                    let lambda = lambda_of(params, body, start, body_end);
                    let outer = lambda.span();
                    exists_chain(keyword, lambda, outer)
                }
            };
        }
        Ok(body)
    }

    /// A bounded binder, `(x y ∈ c)` or `((x y: T) ∈ c)` ([`Bounded`]).
    fn bounded(&self, node: Node<'f>) -> Lowering<Bounded> {
        let kind = NodeKind::BoundedParam;
        let mut vars = Vec::new();
        let mut at = None;
        let mut range = None;
        for part in node.children() {
            if at.is_some() && range.is_none() {
                range = Some(self.expr(part)?);
                continue;
            }
            match part {
                Element::Leaf(leaf) => match leaf.tok() {
                    Tok::LParen | Tok::RParen => {}
                    Tok::KwIn => at = Some(leaf.span()),
                    _ => vars.push((required(name(leaf), kind, "a name")?, None)),
                },
                Element::Node(group) if group.kind() == NodeKind::LambdaParam => {
                    let Param::Named { names, ty, .. } = self.param(group)? else {
                        return Err(Unsupported::Missing(kind, "a named parameter"));
                    };
                    vars.extend(names.into_iter().map(|name| (name, Some(ty.clone()))));
                }
                Element::Node(_) => return Err(Unsupported::Missing(kind, "a name")),
            }
        }
        if vars.is_empty() {
            return Err(Unsupported::Missing(kind, "a name"));
        }
        let at = required(at, kind, "`∈`")?;
        Ok((vars, at, required(range, kind, "its range")?))
    }

    /// `forall (x: T) => P`: the function type `(x: T) -> P` ([`forall_of`]).
    #[inline(never)]
    pub(super) fn forall(&self, node: Node<'f>) -> Lowering<Expr> {
        let (groups, body, keyword) = self.forall_binders(node)?;
        let body_end = element_span(body)?;
        Ok(forall_of(groups, self.expr(body)?, body_end, keyword))
    }

    /// A `forall`'s binders, its body and its keyword. Out of line, so that
    /// [`Self::forall`]'s frame, which every level of a nested `forall`
    /// goes through, holds none of its parsing.
    #[inline(never)]
    fn forall_binders(&self, node: Node<'f>) -> Lowering<(Vec<ForallGroup>, Element<'f>, Span)> {
        let kind = NodeKind::Forall;
        let mut parts = node.children();
        let keyword = match parts.next() {
            Some(Element::Leaf(leaf)) if *leaf.tok() == Tok::KwForall => leaf.span(),
            _ => return Err(Unsupported::Missing(kind, "`forall`")),
        };
        let mut groups: Vec<ForallGroup> = Vec::new();
        let body = loop {
            match required(parts.next(), kind, "`=>` and its body")? {
                Element::Leaf(leaf) => match leaf.tok() {
                    Tok::FatArrow => break required(parts.next(), kind, "its body")?,
                    Tok::Underscore => {
                        let name = Name {
                            text: "_".to_string(),
                            span: leaf.span(),
                        };
                        groups.push((vec![name], false, false, Expr::Hole(leaf.span()), None));
                    }
                    _ => {
                        let name = required(name(leaf), kind, "a parameter")?;
                        let hole = Expr::Hole(name.span);
                        groups.push((vec![name], false, false, hole, None));
                    }
                },
                Element::Node(param) if param.kind() == NodeKind::LambdaParam => {
                    let Param::Named {
                        names,
                        ty,
                        implicit,
                        auto,
                        ..
                    } = self.param(param)?
                    else {
                        return Err(Unsupported::Missing(kind, "a named parameter"));
                    };
                    // A group is shorthand for a parameter per name
                    // (D3679), each checking its own copy of the type.
                    for name in names {
                        groups.push((vec![name], implicit, implicit && auto, ty.clone(), None));
                    }
                }
                Element::Node(param) if param.kind() == NodeKind::BoundedParam => {
                    let (vars, at, range) = self.bounded(param)?;
                    for (name, ty) in vars {
                        let dom = ty.unwrap_or(Expr::Hole(name.span));
                        groups.push((vec![name], false, false, dom, Some((at, range.clone()))));
                    }
                }
                Element::Node(_) => return Err(Unsupported::Missing(kind, "a parameter")),
            }
        };
        if groups.is_empty() {
            return Err(Unsupported::Missing(kind, "a parameter"));
        }
        Ok((groups, body, keyword))
    }

    /// `if c then e` with no `else`, a line of a block.
    fn if_line(&self, node: Node<'f>) -> Lowering<Stmt> {
        let (_, binder, cond) = self.if_head(node)?;
        let then = self.expr(required(node.after(&Tok::KwThen), node.kind(), "`then`")?)?;
        let line = required(node.span(), node.kind(), "tokens")?;
        Ok(Stmt::IfLine(binder, cond, then, line))
    }

    /// The `if`'s span, binder and condition, of an `if` or an `if` line.
    fn if_head(&self, node: Node<'f>) -> Lowering<(Span, Option<Name>, Expr)> {
        let kind = node.kind();
        let start = required(node.first_leaf_is(&Tok::KwIf), kind, "`if`")?.span();
        let (binder, cond) = match node.leaf(&Tok::Colon) {
            Some(_) => {
                let binder = match node.after(&Tok::KwIf) {
                    Some(Element::Leaf(leaf)) => name(leaf),
                    _ => None,
                };
                let binder = required(binder, kind, "its name")?;
                (Some(binder), node.after(&Tok::Colon))
            }
            None => (None, node.after(&Tok::KwIf)),
        };
        let cond = self.expr(required(cond, kind, "its condition")?)?;
        Ok((start, binder, cond))
    }

    /// `if c then a else b`, or `if h: c then …`, which binds a proof.
    #[inline(never)]
    pub(super) fn if_expr(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::If;
        let (start, binder, cond) = self.if_head(node)?;
        let then = self.expr(required(node.after(&Tok::KwThen), kind, "`then`")?)?;
        let otherwise = self.expr(required(node.after(&Tok::KwElse), kind, "`else`")?)?;
        let span = start.to(otherwise.span());
        Ok(Expr::If {
            binder,
            cond: Box::new(cond),
            then: Box::new(then),
            otherwise: Box::new(otherwise),
            span,
        })
    }

    /// `match | p, q => e | …`, `match some | …` or `matches | …`: a lambda
    /// over a `match` on its parameters ([`clause_lambda_of`]).
    #[inline(never)]
    pub(super) fn clause_lambda(&self, node: Node<'f>) -> Lowering<Expr> {
        let ckind = NodeKind::ClauseLambda;
        let keywords: Vec<Leaf<'f>> = node.own_leaves().collect();
        let first = required(keywords.first(), ckind, "`match` or `matches`")?;
        let last = keywords.last().expect("a first");
        let kind = match (first.tok(), keywords.len()) {
            (Tok::KwMatch, 1) => MatchKind::Clause,
            (Tok::KwMatch, _) => MatchKind::ClauseSome,
            _ => MatchKind::ClauseMatches,
        };
        let start = first.span();
        let keyword = start.to(last.span());
        // A loop, as in `match_expr`.
        let mut alts = Vec::new();
        for arm in node.child_nodes() {
            self.clause_arm(arm, kind, &mut alts)?;
        }
        if alts.is_empty() {
            return Err(Unsupported::Missing(ckind, "an alternative"));
        }
        let end = required(last_token(node), ckind, "tokens")?;
        Ok(clause_lambda_of(kind, alts, keyword, start, end))
    }

    /// `| p, q if c => e`, an alternative of a clause lambda of kind `kind`:
    /// its body wrapped in `Some` for `match some`, `True` if a `matches`
    /// alternative leaves it out, none for an absurd one. Pushed to `alts`.
    #[inline(never)]
    fn clause_arm(&self, arm: Node<'f>, kind: MatchKind, alts: &mut Vec<Alt>) -> Lowering<()> {
        let bar = clause_bar(arm)?;
        self.match_arm(arm, alts)?;
        finish_clause_arm(arm, kind, bar, alts)
    }
}

/// The `|` of a clause lambda's alternative.
#[inline(never)]
fn clause_bar(arm: Node<'_>) -> Lowering<Span> {
    if arm.kind() != NodeKind::Arm {
        return Err(Unsupported::Missing(
            NodeKind::ClauseLambda,
            "an alternative",
        ));
    }
    match arm.children().next() {
        Some(Element::Leaf(leaf)) if *leaf.tok() == Tok::Pipe => Ok(leaf.span()),
        _ => Err(Unsupported::Missing(NodeKind::Arm, "`|`")),
    }
}

/// What is left of a clause lambda's alternative, the last of `alts`, once its
/// parts are read.
#[inline(never)]
fn finish_clause_arm(arm: Node<'_>, kind: MatchKind, bar: Span, alts: &mut [Alt]) -> Lowering<()> {
    let alt = super::matching::last(alts);
    if kind != MatchKind::ClauseMatches {
        super::matching::no_guard_without_body(alt.guard.as_ref(), alt.body.as_ref())?;
    }
    alt.body = match (kind, alt.body.take()) {
        (MatchKind::ClauseMatches, None) => Some(clause_true(bar)),
        (MatchKind::ClauseSome, Some(body)) => Some(clause_some(body, bar)),
        (_, body) => body,
    };
    let end = required(last_token(arm), NodeKind::Arm, "tokens")?;
    alt.span = bar.to(end);
    Ok(())
}

/// `E-PATTERN-REPEAT` if a lambda's parameters, names and patterns
/// together, bind a name twice.
fn no_repeated_params(params: &[LamParam]) -> Lowering<()> {
    let mut patterns = Vec::new();
    for param in params {
        match param {
            LamParam::Plain(name, None) | LamParam::Typed(name, _, _) => {
                patterns.push(Pattern::Var(name.clone()))
            }
            LamParam::Plain(_, Some(pattern)) | LamParam::TypedPattern(_, pattern, _) => {
                patterns.push(pattern.clone())
            }
        }
    }
    no_repeat(&patterns, RepeatPlace::Lambda)
}

/// An element's first token's span: where the parser starts a span it
/// builds with `start.to(…)`.
fn first_token(element: Element<'_>) -> Lowering<Span> {
    match element {
        Element::Leaf(leaf) => Ok(leaf.span()),
        Element::Node(node) => {
            let first = node.file().tokens().get(node.token_range().start);
            Ok(required(first, node.kind(), "tokens")?.span)
        }
    }
}

/// An element's whole span, from its first token to its last one: a
/// construct built from it ends there, closing brackets of what it holds
/// included.
fn element_span(element: Element<'_>) -> Lowering<Span> {
    match element {
        Element::Leaf(leaf) => Ok(leaf.span()),
        Element::Node(node) => required(node.span(), node.kind(), "tokens"),
    }
}

#[cfg(test)]
mod tests {
    use crate::lower::coverage::report;
    use crate::tree::NodeKind;

    /// Each binding and section kind, in the forms whose lowering depends on what
    /// surrounds it, lowers whole.
    #[test]
    fn binding_and_sections_lower() {
        let bodies = [
            "x => x",
            "_ => 0",
            "x y => f x y",
            "(x: Nat) => x",
            "(x y: Nat) z => x",
            "x (y: A) z => y",
            "[a: Type] (x: a) => x",
            "[auto h: P] [auto Ord a] => h",
            "f (x => x) y",
            "xs.map .f",
            "xs.map .f.g",
            "xs.map (.f a b)",
            ".f a",
            ".f().g",
            ".f () x",
            ".f -1 C { x = 1 } y",
            "(.id == id)",
            "(.f a == b && c)",
            "(.f |> g)",
            "xs |> .drop 1",
            "xs |> .f.g()",
            "(+ 1) (k +) (&&) (-)",
            "(== 'S') (> 1) (x >=)",
            "(in xs) (∉ xs) (x ∈)",
            "(<-> p) (|| a && b && c) (a ||) (a < b &&)",
            "∀ n => n = n",
            "∀ (x y: Nat) [a: Type] [auto h: P] _ => x = y",
            "forall n => exists m => n < m",
            "∃ (a b: Nat) c => a = b",
            "∃ x => ∃ y => x = y",
            "if c then a else b",
            "if h: c then a else if d then b else e",
            "match | A, b => b | _, _ => c",
            "match | x if x > 0 => 1 | _ => 0",
            "match | () ",
            "match some | A => 1 | B => 2",
            "(let x := 1; x + 1)",
            "(let _ := 1; 2)",
            "(let C := c; 2)",
            "(let x : Nat := 1; x)",
            "(a; b; c)",
            "(a; let x := 1; x)",
            "(a, b) x {c, d} => a",
            "((a, b): P) (y: A) => a",
            "(let (a, b) := p; a)",
            "(let (a, b) : P := p; a)",
            "(let MkPair a b := p; a)",
            "match | (a, b), [c, ..d] => a",
        ];
        let mut text: String = bodies
            .iter()
            .enumerate()
            .map(|(i, body)| format!("test \"{i}\" := {body}\n"))
            .collect();
        text.push_str(
            "def f (x: Nat): Nat :=\n  let y: Nat :=\n    let z := x\n    z\n  @[tailrec] def g (n: \
             Nat): Nat := n\n  theorem t: g 0 = 0 := byComputing\n  def k: Nat := 1\n  g y; k\n  let w := \
             k\n  print w\n  def m: Nat := w\n  m\n\
             def p: Nat -> Bool := matches\n  | 0\n  | 1 => False\n\
             def q: Nat -> Nat := match\n  | 0 => 1\n  | n => n\n",
        );
        let report = report(&text);
        assert_eq!(report.errors, []);
        assert_eq!(report.unsupported, []);
        let mut kinds = vec![NodeKind::Test; bodies.len()];
        kinds.extend([NodeKind::Def; 3]);
        assert_eq!(report.lowered, kinds);
        assert_eq!(report.expressions.unsupported, []);
    }
}
