//! A lint's fix with a trial (docs/proposals/lint.md §3.2): a convertible
//! or proved-equal fix is offered as a code action whose command is
//! [`LINT_FIX`], not as an edit. The command is a job for the checker
//! thread, which has the project: it tries the edits with the promise the
//! lint's class makes ([`LiveProject::trial`], as a rename does), and only
//! if the trial finds nothing keeps the checked state and has the edit
//! applied: by `workspace/applyEdit` when the client takes it (VS Code),
//! else as the command's answer (the playground applies it itself).
//! A file on its own is tried the same way as a project of that one file.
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
use stitchwort_driver::live::{Edit, LiveProject, Place, Progress, Trial, TrialOutcome};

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

/// The name of the one file of the project a file on its own is tried in.
const ALONE: &str = "file.sw";

/// Tries the fix `edits` of lint `lint` in the file `relative` of `live`,
/// which is checked, against the promise the fix's class makes. Passing, it
/// is left applied and checked; otherwise the project is put back and the
/// failure says what the fix would break.
fn try_fix(
    live: &mut LiveProject,
    relative: &str,
    edits: &[([u32; 4], String)],
    code: &str,
    lint: &stitchwort_elab::lint::Lint,
    doing: &str,
) -> Result<Trial, Failure> {
    let trial_edits: Vec<Edit> = (edits.iter())
        .map(|(range, new_text)| Edit {
            place: Place::Program(relative.to_string()),
            range: *range,
            new_text: new_text.clone(),
        })
        .collect();
    // A fix of one edit that replaces what the lint reported (a
    // definition's body) may be another class than its lint's.
    let class = match (edits, live.text(relative)) {
        ([(at, _)], Some(text)) => {
            stitchwort_driver::fixes::fix_class(code, text, *at).unwrap_or(lint.class)
        }
        _ => lint.class,
    };
    let trial = match live.trial(&trial_edits, &promise_of(class)) {
        Ok(TrialOutcome::Checked(trial)) => trial,
        Ok(TrialOutcome::Refused(refusals)) => {
            let lines: Vec<String> = refusals.iter().map(|r| r.describe(doing)).collect();
            return Err(fail(lines.join("\n")));
        }
        Err(_) => {
            return Err(fail(
                "the text changed during the trial: ask for the fix again",
            ));
        }
    };
    if !trial.problems.is_empty() {
        let lines = trial.problems.describe(doing);
        let _ = live.restore(trial);
        return Err(fail(format!("not applied: {}", lines.join("\n"))));
    }
    Ok(trial)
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
        let doing = format!("the fix of `{}`", lint.name);
        let full = match self.project_of(path) {
            Some((key, relative)) => {
                let Some(Work::Project(p)) = self.work.get_mut(&key) else {
                    return Err(fail("this fix is checked on the project first"));
                };
                if !p.live.settled() {
                    return Err(fail(
                        "the project is still being checked: try the fix again in a moment",
                    ));
                }
                if p.live.lint_excluded(&relative) {
                    return Err(fail(format!(
                        "`{relative}` is excluded from lints in stitchwort.yaml"
                    )));
                }
                let trial = try_fix(&mut p.live, &relative, &edits, code, lint, &doing)?;
                p.live.keep(trial);
                let answers = p.live.answers();
                self.last = Some(key.clone());
                self.publish_as(&key, true, answers, false);
                file_of(&key, &relative)
            }
            None => {
                // A file on its own has no project to try the fix on, so it
                // is tried on a project of that file alone, checked as the
                // file is. The file itself stays as it is: the edit the
                // client applies makes it check the new text.
                let Some(Work::File(file)) = self.work.get(path) else {
                    return Err(fail("this file isn't open"));
                };
                if file.pending() {
                    return Err(fail(
                        "the file is still being checked: try the fix again in a moment",
                    ));
                }
                // A project's file declares its namespace (`Main` is the name
                // of a file without the line, which a project doesn't take),
                // so a file on its own gets one, and the edits move down
                // with the text.
                let declared = file.text().lines().any(|l| l.starts_with("namespace "));
                let (text, moved) = if declared {
                    (file.text().to_string(), edits.clone())
                } else {
                    let moved = (edits.iter())
                        .map(|([l1, c1, l2, c2], new_text)| {
                            ([l1 + 1, *c1, l2 + 1, *c2], new_text.clone())
                        })
                        .collect();
                    (format!("namespace Alone\n{}", file.text()), moved)
                };
                let files = BTreeMap::from([(ALONE.to_string(), text)]);
                let mut session = super::with_lone_library(
                    super::library_session(&self.options),
                    &self.options,
                    &*self.source,
                    path,
                );
                session.share_cancel_flag(self.cancel.flag());
                let mut alone = LiveProject::new_loading_on_demand(session, "file", None, files);
                alone.caller_clears_cancel();
                loop {
                    match alone.step() {
                        Ok(Progress::Checked { .. }) => {}
                        Ok(_) => break,
                        Err(_) => return Err(fail("the check was cancelled: try the fix again")),
                    }
                }
                if let Some(why) = alone.fatal().first() {
                    return Err(fail(format!(
                        "can't check the file for the fix: {}",
                        why.message
                    )));
                }
                let trial = try_fix(&mut alone, ALONE, &moved, code, lint, &doing)?;
                alone.keep(trial);
                path.to_path_buf()
            }
        };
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
