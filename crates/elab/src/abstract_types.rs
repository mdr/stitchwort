//! Abstract types (docs/proposals/abstract-types.md, D3867, D3868):
//! `abstract type T … = …` hides T's representation outside its **home**,
//! the namespace it is declared in and those beneath it (in the library,
//! T's own namespace, `Std.Bag`, since the library declares every type
//! directly under `Std`). Outside the home, building a T by hand, reading
//! a field, taking one apart (a pattern, `cases`) and updating a field are
//! `E-ABSTRACT`, which lists T's functions.
//!
//! Only the elaborator enforces this: the kernel sees the same terms as
//! for an ordinary type, and refusing more programs can't make anything
//! false (§5.3). The mark is in no content hash; the home is a table row,
//! so it is in the declaring unit's interface digest.

use stitchwort_core::{DataId, DefId};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Elaborator;
use crate::scope::display;

/// What a use outside the home would do with an abstract type's insides.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Use<'a> {
    /// A record literal or a constructor.
    Build,
    /// A field, by dot notation or by its projection's name.
    Read(&'a str),
    /// A pattern of the type, or `cases` on a value of it.
    Match,
    /// `{ x | f = … }`.
    Update,
}

impl Elaborator {
    /// Records `d`, just declared `abstract`, with its home.
    pub(crate) fn mark_abstract(&mut self, d: DataId) {
        let home = if self.unit.loading_prelude {
            self.data_key(d)
        } else {
            self.root().trim_end_matches('.').to_string()
        };
        self.tables
            .abstract_homes
            .insert(&self.session.owners, d, home);
    }

    /// Whether `d` was declared `abstract`.
    pub(crate) fn is_abstract(&self, d: DataId) -> bool {
        self.tables.abstract_homes.contains_key(&d)
    }

    /// `d`'s home, if `d` is abstract and the declaration being elaborated
    /// is outside it.
    pub(crate) fn abstract_outside(&self, d: DataId) -> Option<&str> {
        let home = self.tables.abstract_homes.get(&d)?;
        (!self.inside_home(home)).then_some(home.as_str())
    }

    /// Whether the declaration being elaborated is in `home`: its key, or
    /// for one without a key (a test, an expression typed in) its module's
    /// namespace, is `home` or under it. A program without a namespace line
    /// is one home.
    fn inside_home(&self, home: &str) -> bool {
        if home.is_empty() {
            return true;
        }
        let owner = self.decl.owner.borrow();
        let here = match owner.first() {
            Some(key) => key.as_str(),
            None => self.root().trim_end_matches('.'),
        };
        here.strip_prefix(home)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    }

    /// The abstract type and field that declaration `id` is about, if `id`
    /// is one of an abstract record's projections or a shared field of an
    /// abstract data type (`T.f`, where `f` is a field of one of `T`'s
    /// constructors), or a lemma generated under it (`T.f.update.g`). The
    /// home can't declare anything else named `T.f`: it would clash with the
    /// field.
    pub(crate) fn abstract_field(&self, id: DefId) -> Option<(DataId, String)> {
        if self.tables.abstract_homes.is_empty() {
            return None;
        }
        let def = self.kernel.def(id);
        if def.instance() {
            return None;
        }
        let path = def.path();
        self.tables.abstract_homes.keys().copied().find_map(|d| {
            let rest = path.strip_prefix(&*self.data_key(d))?.strip_prefix('.')?;
            let field = rest.split('.').next().unwrap_or(rest);
            let data = self.kernel.data(d);
            data.ctors()
                .iter()
                .any(|c| c.fields.iter().any(|(n, _)| **n == *field))
                .then(|| (d, field.to_string()))
        })
    }

    /// `E-ABSTRACT` if `id`, named or found by dot notation at `span`, is
    /// a field of an abstract type (as [`Self::abstract_field`]) and the
    /// declaration being elaborated is outside its home.
    pub(crate) fn check_abstract_def(&self, id: DefId, span: Span) -> crate::Result<()> {
        match self.abstract_field(id) {
            Some((d, field)) if self.abstract_outside(d).is_some() => {
                Err(self.abstract_error(d, span, Use::Read(&field)))
            }
            _ => Ok(()),
        }
    }

    /// `E-ABSTRACT` if `d` is abstract and the declaration being elaborated
    /// is outside its home: `what` would use its representation.
    pub(crate) fn check_abstract(&self, d: DataId, span: Span, what: Use<'_>) -> crate::Result<()> {
        match self.abstract_outside(d) {
            Some(_) => Err(self.abstract_error(d, span, what)),
            None => Ok(()),
        }
    }

    /// `E-ABSTRACT` at `span`, for `what` done to abstract type `d` outside
    /// its home.
    pub(crate) fn abstract_error(&self, d: DataId, span: Span, what: Use<'_>) -> Diagnostic {
        let ty = display(&self.data_key(d)).to_string();
        let short = crate::scope::short(&ty).to_string();
        let home = self
            .tables
            .abstract_homes
            .get(&d)
            .cloned()
            .unwrap_or_default();
        let (message, label) = match what {
            Use::Build => (
                format!("`{short}` is abstract: it can't be built by hand outside `{home}`"),
                format!("builds a `{short}` from its representation"),
            ),
            Use::Read(field) => (
                format!(
                    "`{short}` is abstract: its field `{field}` can't be read outside `{home}`"
                ),
                format!("reads `{short}`'s representation"),
            ),
            Use::Match => (
                format!("`{short}` is abstract: it can't be taken apart outside `{home}`"),
                format!("looks inside a `{short}`"),
            ),
            Use::Update => (
                format!("`{short}` is abstract: its fields can't be updated outside `{home}`"),
                format!("changes a `{short}`'s representation"),
            ),
        };
        let functions = self.abstract_functions(d);
        // Named as the type is, from the namespace it is declared in:
        // `Tally.vote`, `Bag.count`.
        let key = self.data_key(d);
        let around = crate::scope::parent(&key).map(|p| format!("{p}."));
        let named = |f: &str| match &around {
            Some(p) => f.strip_prefix(p.as_str()).unwrap_or(f).to_string(),
            None => f.to_string(),
        };
        let listed = if functions.is_empty() {
            format!("`{short}` has no functions yet")
        } else {
            let mut shown: Vec<String> = functions
                .iter()
                .take(12)
                .map(|f| format!("`{}`", named(f)))
                .collect();
            if functions.len() > 12 {
                shown.push(format!("and {} more", functions.len() - 12));
            }
            format!(
                "outside `{home}`, a `{short}` is made, read and changed with its functions: {}",
                shown.join(", ")
            )
        };
        Diagnostic::error("E-ABSTRACT", message)
            .with_label(span, label)
            .with_note(listed)
            .with_note(format!(
                "if none of them does what you need, a function is missing from `{short}`'s \
                 library: add it in `{home}`, stated with `{short}`'s functions only"
            ))
    }

    /// For abstract type `d`, just declared: no instance is derived (`==`,
    /// `Show`, `Ord`, `Finite`, a decision), since a derived one would
    /// compare or print the representation; each gets the reason, for the
    /// note when one is wanted. The home declares the ones it wants, with
    /// the type's functions.
    pub(crate) fn no_derived_instances(&mut self, d: DataId) {
        let home = self
            .tables
            .abstract_homes
            .get(&d)
            .cloned()
            .unwrap_or_default();
        let why = format!("it is abstract, so its home `{home}` declares the instances it has");
        let owners = &self.session.owners;
        for table in [
            &mut self.tables.no_eq,
            &mut self.tables.no_show,
            &mut self.tables.no_ord,
            &mut self.tables.no_finite,
            &mut self.tables.no_decide,
        ] {
            table.insert(owners, d, why.clone());
        }
    }

    /// The public functions of abstract type `d`: the definitions in its
    /// namespace that aren't its fields, theorems, instances or names the
    /// compiler made.
    fn abstract_functions(&self, d: DataId) -> Vec<String> {
        let key = self.data_key(d);
        let prefix = format!("{key}.");
        let data = self.kernel.data(d);
        let is_field = |name: &str| {
            data.ctors()
                .iter()
                .any(|c| c.fields.iter().any(|(n, _)| **n == *name))
        };
        let g = self.ev();
        let mut out: Vec<String> = (g.env.defs().iter())
            .filter(|def| !def.theorem() && !def.instance())
            .filter_map(|def| {
                let rest = def.path().strip_prefix(&prefix)?;
                let first = rest.split('.').next().unwrap_or(rest);
                (!rest.contains('%') && !rest.contains('.') && !is_field(first))
                    .then(|| def.path().to_string())
            })
            .collect();
        out.sort();
        out.dedup();
        out
    }
}
