//! The error a declaration met, shown in the editor while the checker still
//! tries the declaration in other ways, which can take minutes (SW-8395;
//! `stitchwort_elab::progress`, "held back").
//!
//! It comes in the middle of [`Checker::step`], on the checker's thread,
//! from inside the elaborator, so what is needed to publish it is put aside
//! before the step ([`begin`]) and taken away after it ([`end`]). A check
//! on a thread with no step running (a search, a start-up fill) shows
//! nothing.
//!
//! What is shown is the diagnostics last published for the file, if they
//! are of the text being checked, and the error besides, as a warning that
//! says it is provisional: a warning that becomes an error is calmer than
//! an error that vanishes. [`Checker::published`] stays what the last
//! answers said, and [`Checker::held`] names the files whose client was told
//! something else, until the file's answers are published, or an edit, a
//! stopped step or a panic takes the error back ([`Checker::drop_held`]).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crossbeam_channel::{Receiver, Sender};
use lsp_server::{Message, Notification};
use lsp_types::notification::{self, Notification as _};
use lsp_types::{DiagnosticSeverity, PublishDiagnosticsParams, Url};
use stitchwort_core::collections::HashMap;
use stitchwort_driver::live::{Place, held_diagnostic};
use stitchwort_elab::progress::{self, Held};
use stitchwort_syntax::{Diagnostic, RecordedSources};

use super::source::Source;
#[cfg(target_family = "wasm")]
use super::wasm::FileUrl as _;
use super::{Checker, Edit, WorkspaceNav, diagnostic, library_text};

/// The diagnostics published for each file, with the version of its text.
type Published = HashMap<Url, (Option<i32>, Vec<lsp_types::Diagnostic>)>;

/// What a step needs to show an error, as it was when the step began.
struct Step {
    /// The workspace, and what the names of its files start with, if it is
    /// a project.
    key: PathBuf,
    prefix: Option<String>,
    sender: Sender<Message>,
    cancel: Arc<AtomicBool>,
    waiting: Option<Receiver<Edit>>,
    open: BTreeMap<PathBuf, (i32, String)>,
    /// For a note that points into the library ([`library_text::noted`]).
    open_library: Arc<library_text::OpenTexts>,
    source: Arc<dyn Source>,
    published: Published,
    /// The errors shown, each with the declaration it is in.
    shown: Vec<(String, Url, lsp_types::Diagnostic)>,
    /// Every file something was published for: whether an error is shown
    /// in it now.
    touched: BTreeMap<Url, bool>,
}

thread_local! {
    static STEP: RefCell<Option<Step>> = const { RefCell::new(None) };
}

/// Has the errors held back given to the step that meets them. Without a
/// host's own notes ("still checking") none are printed.
pub(super) fn install() {
    progress::report_to(|_| {});
    progress::show_held_errors(show);
}

/// The diagnostics last published for `uri`, if they are of the text at
/// `version`: those of an older text may be about places that have moved.
fn of_version(
    published: &Published,
    uri: &Url,
    version: Option<i32>,
) -> Vec<lsp_types::Diagnostic> {
    (published.get(uri))
        .filter(|(at, _)| *at == version)
        .map_or(Vec::new(), |(_, diagnostics)| diagnostics.clone())
}

pub(super) fn send(
    sender: &Sender<Message>,
    uri: Url,
    version: Option<i32>,
    diagnostics: Vec<lsp_types::Diagnostic>,
) {
    let params = PublishDiagnosticsParams {
        uri,
        diagnostics,
        version,
    };
    let n = Notification::new(notification::PublishDiagnostics::METHOD.to_string(), params);
    let _ = sender.send(n.into());
}

/// The handler of [`progress::show_held_errors`].
fn show(held: Held<'_>) {
    STEP.with_borrow_mut(|step| {
        let Some(step) = step else { return };
        match held {
            Held::Found {
                declaration,
                sources,
                error,
                ..
            } => step.found(declaration, sources, error),
            Held::Accepted { declaration, .. } => step.accepted(declaration),
        }
    });
}

impl Step {
    fn found(&mut self, declaration: &str, sources: &RecordedSources, error: &Diagnostic) {
        // An edit is on its way: this may be about text it replaces.
        let edited = self.waiting.as_ref().is_some_and(|w| !w.is_empty());
        if edited || self.cancel.load(Ordering::Relaxed) {
            return;
        }
        let Some((path, text, live)) = held_diagnostic(sources, self.prefix.as_deref(), error)
        else {
            return;
        };
        let ws = WorkspaceNav {
            project: self.prefix.is_some(),
            ..Default::default()
        };
        let Some(uri) = ws.uri(&self.key, &Place::Program(path)) else {
            return;
        };
        let open = (uri.to_file_path().ok()).and_then(|path| self.open.get(&path));
        if open.is_some_and(|(_, open)| open != text) {
            return;
        }
        let version = open.map(|(version, _)| *version);
        let moves = library_text::noted(&self.open_library, &*self.source, std::iter::once(&live));
        let mut shown = diagnostic(&ws, &self.key, &live, &moves);
        // Checked again with the same text, after another file's edit: the
        // error is there already, and stays until the answers come.
        let there = (of_version(&self.published, &uri, version).iter())
            .any(|d| d.range == shown.range && d.code == shown.code);
        if there {
            return;
        }
        shown.severity = Some(DiagnosticSeverity::WARNING);
        shown.message = format!(
            "still checking, found so far: {}\nother ways of checking `{declaration}` are being \
             tried: this is an error only if they fail too",
            shown.message
        );
        shown.data = Some(serde_json::json!({ "provisional": true }));
        self.shown
            .push((declaration.to_string(), uri.clone(), shown));
        self.publish(uri, version);
    }

    fn accepted(&mut self, declaration: &str) {
        let (gone, left) = std::mem::take(&mut self.shown)
            .into_iter()
            .partition(|(of, ..)| of == declaration);
        self.shown = left;
        let gone: Vec<(String, Url, lsp_types::Diagnostic)> = gone;
        let files: std::collections::BTreeSet<Url> =
            gone.into_iter().map(|(_, uri, _)| uri).collect();
        for uri in files {
            let version = (uri.to_file_path().ok())
                .and_then(|path| self.open.get(&path))
                .map(|(version, _)| *version);
            self.publish(uri, version);
        }
    }

    /// Publishes what is known of the file `uri` now.
    fn publish(&mut self, uri: Url, version: Option<i32>) {
        let mut diagnostics = of_version(&self.published, &uri, version);
        let before = diagnostics.len();
        let here = self.shown.iter().filter(|(_, of, _)| *of == uri);
        diagnostics.extend(here.map(|(.., d)| d.clone()));
        self.touched.insert(uri.clone(), diagnostics.len() > before);
        send(&self.sender, uri, version, diagnostics);
    }
}

impl Checker {
    /// Before a step of the workspace `key`, whose files' names start with
    /// `prefix` if it is a project: errors met from now on are shown.
    pub(super) fn show_held(&self, key: &Path, prefix: Option<String>) {
        STEP.set(Some(Step {
            key: key.to_path_buf(),
            prefix,
            sender: self.sender.clone(),
            cancel: self.cancel.flag(),
            waiting: self.waiting.clone(),
            open: self.open.clone(),
            open_library: self.options.open_library.clone(),
            source: self.source.clone(),
            published: self.published.clone(),
            shown: Vec::new(),
            touched: BTreeMap::new(),
        }));
    }

    /// After a step, whether it ended or panicked.
    pub(super) fn held_shown(&mut self) {
        if let Some(step) = STEP.take() {
            self.held.extend(step.touched);
        }
        // What a stopped `check` would print, which nothing here asks for.
        progress::found_reported();
    }

    /// Takes back the errors shown that no answers have settled: the text
    /// has changed, or the step that met them didn't end.
    pub(super) fn drop_held(&mut self) {
        for (uri, showing) in &mut self.held {
            if !std::mem::replace(showing, false) {
                continue;
            }
            let version = (uri.to_file_path().ok())
                .and_then(|path| self.versions.get(&path))
                .copied();
            let diagnostics = of_version(&self.published, uri, version);
            send(&self.sender, uri.clone(), version, diagnostics);
        }
    }
}
