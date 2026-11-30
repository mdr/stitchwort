//! A lint's fix with a trial (docs/proposals/lint.md §3.2): a convertible
//! or proved-equal fix is offered as a code action whose command is
//! [`LINT_FIX`], not as an edit. The command is a job for the checker
//! thread, which has the project: it tries the edits with the promise the
//! lint's class makes ([`LiveProject::trial`], as a rename does), and only
//! if the trial finds nothing keeps the checked state and has the edit
//! applied: by `workspace/applyEdit` when the client takes it (VS Code),
//! else as the command's answer (the playground applies it itself).
//! Otherwise the project is put back and the answer is an error saying
//! what the fix would break. Same-term and same-statement fixes are plain
//! edits: their class is tested per lint.
//!
//! [`LiveProject::trial`]: stitchwort_driver::live::LiveProject::trial

use std::collections::BTreeMap;
use std::path::Path;

#[cfg(target_family = "wasm")]
use super::wasm::FileUrl as _;
use lsp_server::{Request, RequestId, Response};
use lsp_types::Url;
use serde_json::{Value, json};
use stitchwort_driver::lint_fix::promise_of;
use stitchwort_driver::live::{Edit, Place, TrialOutcome};

use super::rename::{Failure, RenameJob, fail, file_of};
use super::{Checker, Main, Work, range};

/// The command that applies a lint's fix once its trial passes. Its one
/// argument is `{"uri", "code", "edits": [{"range": [l1, c1, l2, c2],
/// "newText"}]}`.
pub const LINT_FIX: &str = "stitchwort.lintFix";

impl Main {
    /// `workspace/executeCommand` of [`LINT_FIX`]: a job for the checker.
    pub(super) fn lint_fix_request(&self, request: Request) {
        let id = request.id.clone();
        let refuse = |message: &str| {
            let response = Response::new_err(
                id.clone(),
                lsp_server::ErrorCode::InvalidParams as i32,
                message.to_string(),
            );
            let _ = self.connection.sender.send(response.into());
        };
        let Some(argument) = request.params.pointer("/arguments/0") else {
            return refuse("stitchwort.lintFix takes one argument");
        };
        let uri = (argument.get("uri").and_then(Value::as_str)).and_then(|u| Url::parse(u).ok());
        let code = argument.get("code").and_then(Value::as_str);
        let edits: Option<Vec<([u32; 4], String)>> = (argument.get("edits"))
            .and_then(Value::as_array)
            .and_then(|edits| {
                edits
                    .iter()
                    .map(|e| {
                        let range: [u32; 4] =
                            serde_json::from_value(e.get("range")?.clone()).ok()?;
                        Some((range, e.get("newText")?.as_str()?.to_string()))
                    })
                    .collect()
            });
        let (Some(uri), Some(code), Some(edits)) = (uri, code, edits) else {
            return refuse("stitchwort.lintFix's argument isn't {uri, code, edits}");
        };
        let Ok(path) = uri.to_file_path() else {
            return refuse("a lint's fix applies to the files of a project");
        };
        let job = RenameJob::LintFix {
            id,
            path,
            code: code.to_string(),
            edits,
            document_changes: self.document_changes,
        };
        let _ = self.to_checker.send(super::Edit::Rename(job));
    }
}

impl Checker {
    /// Tries a lint's fix on the project of `path` and, if the trial finds
    /// nothing, keeps it and has it applied.
    pub(super) fn lint_fix(
        &mut self,
        path: &Path,
        code: &str,
        edits: Vec<([u32; 4], String)>,
        document_changes: bool,
    ) -> Result<Value, Failure> {
        let Some(lint) = stitchwort_elab::lint::by_code(code) else {
            return Err(fail(format!("`{code}` isn't a lint")));
        };
        if let Some(why) = &self.stopped {
            return Err(fail(why.clone()));
        }
        let Some((key, relative)) = self.project_of(path) else {
            return Err(fail(
                "this fix is checked on the project first, and this file is checked on its own",
            ));
        };
        let Some(Work::Project(p)) = self.work.get_mut(&key) else {
            return Err(fail("this fix is checked on the project first"));
        };
        if p.live.pending() {
            return Err(fail(
                "the project is still being checked: try the fix again in a moment",
            ));
        }
        if p.live.lint_excluded(&relative) {
            return Err(fail(format!(
                "`{relative}` is excluded from lints in stitchwort.yaml"
            )));
        }
        let doing = format!("the fix of `{}`", lint.name);
        let trial_edits: Vec<Edit> = (edits.iter())
            .map(|(range, new_text)| Edit {
                place: Place::Program(relative.clone()),
                range: *range,
                new_text: new_text.clone(),
            })
            .collect();
        // A fix of one edit that replaces what the lint reported (a
        // definition's body) may be another class than its lint's.
        let class = match (&edits[..], p.live.text(&relative)) {
            ([(at, _)], Some(text)) => {
                stitchwort_driver::fixes::fix_class(code, text, *at).unwrap_or(lint.class)
            }
            _ => lint.class,
        };
        let trial = match p.live.trial(&trial_edits, &promise_of(class)) {
            Ok(TrialOutcome::Checked(trial)) => trial,
            Ok(TrialOutcome::Refused(refusals)) => {
                let lines: Vec<String> = refusals.iter().map(|r| r.describe(&doing)).collect();
                return Err(fail(lines.join("\n")));
            }
            Err(_) => {
                return Err(fail(
                    "the text changed during the trial: ask for the fix again",
                ));
            }
        };
        if !trial.problems.is_empty() {
            let lines = trial.problems.describe(&doing);
            let _ = p.live.restore(trial);
            return Err(fail(format!("not applied: {}", lines.join("\n"))));
        }
        p.live.keep(trial);
        let answers = p.live.answers();
        let full = file_of(&key, &relative);
        let text_edits: Vec<Value> = (edits.iter())
            .map(|(r, new_text)| json!({ "range": range(*r), "newText": new_text }))
            .collect();
        let uri = Url::from_file_path(&full).map_err(|()| fail("not a file path"))?;
        let edit = if document_changes {
            json!({ "documentChanges": [{
                "textDocument": { "uri": uri, "version": self.versions.get(&full) },
                "edits": text_edits,
            }] })
        } else {
            json!({ "changes": BTreeMap::from([(uri.to_string(), text_edits)]) })
        };
        self.last = Some(key.clone());
        self.publish_as(&key, true, answers, false);
        if self.options.apply_edit {
            self.requests += 1;
            let request = Request::new(
                RequestId::from(format!("stitchwort-{}", self.requests)),
                "workspace/applyEdit".to_string(),
                json!({ "label": format!("Fix `{}`", lint.name), "edit": edit }),
            );
            let _ = self.sender.send(request.into());
            return Ok(Value::Null);
        }
        Ok(edit)
    }
}
