//! The code actions whose edit takes one or more checks of the file: the
//! splits away from a `?`, those at a `?` where a hypothesis may rule out
//! cases, and "Expand rewrite repeatedly".
//!
//! For a client that applies edits the server sends
//! (`workspace/applyEdit`), such an action is offered by what is known
//! without a check, with the command [`WORK_OUT`] in place of an edit: the
//! check waits until the action is picked. The edit is then sent to the
//! client, or a message saying why there is none. For another client the
//! check runs before the actions are listed, and one that comes to nothing
//! isn't listed.

use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use lsp_server::{ErrorCode, Message, Notification, Request, RequestId};
use lsp_types::{MessageType, Position, TextEdit, Url};
use serde_json::{Value, json};
use stitchwort_driver::at as pos;

use super::source::Source;
use super::split::{self, Refused};
use super::{
    Main, Options, Search, SearchKind, SearchTarget, Searches, Settings, arms, expand_edit,
    expand_target, locate, lock, split_action, with_context, with_cursor,
};

/// The command of a [`Costly`] action: works its edit out and has the
/// client apply it. Its one argument is [`Picked`].
pub const WORK_OUT: &str = "stitchwort.workOutAction";

/// What a pending [`WORK_OUT`] is called ([`super::PendingSearch::kind`]).
pub(super) const PICKED: &str = "pickedAction";

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, PartialEq, Eq)]
pub(super) enum Costly {
    /// Splitting the variable of an arm into its type's constructors.
    Split(arms::Split),
    /// Splitting a parameter of a definition whose body isn't a `?`.
    SplitBody(split::Body),
    /// Splitting a variable at a `?`.
    SplitHole(split::Hole),
    /// Replacing the `rewrite repeatedly` at this byte with the `rewrite`
    /// steps it made.
    Expand(usize),
}

/// The argument of [`WORK_OUT`]: the positions in `action` are those of the
/// text at `version`.
#[derive(serde::Serialize, serde::Deserialize)]
struct Picked {
    uri: Url,
    version: i32,
    action: Costly,
}

impl Costly {
    /// The action for the cursor at `at`, as far as the text tells.
    pub fn at(text: &str, at: Position) -> Option<Costly> {
        split::parameter_body(text, at.line, at.character)
            .map(Costly::SplitBody)
            .or_else(|| expand_target(text, at).map(Costly::Expand))
            .or_else(|| {
                arms::split_target(text, at.line, at.character)
                    .filter(|s| split::is_open(text, s))
                    .map(Costly::Split)
            })
    }

    fn title(&self) -> String {
        match self {
            Costly::Split(split) => format!("Split `{}` into its cases", split.name),
            Costly::SplitBody(body) => format!("Split on `{}`", body.name),
            Costly::SplitHole(hole) => format!("Split on `{}`", hole.name),
            Costly::Expand(_) => "Expand rewrite repeatedly".to_string(),
        }
    }

    /// The variable it splits.
    fn variable(&self) -> Option<&str> {
        match self {
            Costly::Split(split) => Some(&split.name),
            Costly::SplitBody(body) => Some(&body.name),
            Costly::SplitHole(hole) => Some(&hole.name),
            Costly::Expand(_) => None,
        }
    }

    /// The code action with its edit, or what to tell the user there is
    /// instead.
    pub fn work_out(
        &self,
        server: &Options,
        source: &dyn Source,
        target: SearchTarget,
        uri: &Url,
        versioned: Option<i32>,
        cancel: Arc<AtomicBool>,
    ) -> Result<Value, String> {
        let action = |edits: &[TextEdit]| split_action(&self.title(), uri, versioned, edits);
        match self {
            Costly::Split(split) if split.used => {
                split::split_arm(server, source, &target, split, &cancel)
                    .map(|edits| action(&edits))
                    .map_err(|why| why.message(&split.name))
            }
            Costly::Split(split) => {
                let text = target.text.clone();
                let (line, character) = split.body;
                let found = with_context(
                    server,
                    source,
                    target.clone(),
                    line,
                    character,
                    cancel.clone(),
                    |session, context| {
                        let context = context.ok_or(Refused::Unreached)?;
                        let patterns = (session.split_patterns(&context, &split.name))
                            .ok_or(Refused::NoCases)?;
                        let mentioned =
                            split::is_mentioned(&split.name, &context.locals, &context.facts);
                        Ok((patterns, mentioned))
                    },
                );
                found
                    .unwrap_or(Err(Refused::Unreached))
                    .and_then(|(patterns, mentioned)| {
                        match mentioned {
                            true => split::split_unused(
                                server, source, &target, split, &patterns, &cancel,
                            ),
                            false => arms::split_arm(&text, split, &patterns).map(|e| vec![e]),
                        }
                        .ok_or(Refused::Unclear)
                    })
                    .map(|edits| {
                        with_cursor(action(&edits), uri, &text, &edits)
                    })
                    .map_err(|why| why.message(&split.name))
            }
            Costly::SplitBody(body) => {
                split::split_body(server, source, &target, body, &cancel)
                    .map(|edits| action(&edits))
                    .map_err(|why| why.message(&body.name))
            }
            Costly::SplitHole(hole) => split::split_hole(server, source, &target, hole, &cancel)
                .map(|edits| with_cursor(action(&edits), uri, &target.text, &edits))
                .ok_or_else(|| Refused::Unclear.message(&hole.name)),
            Costly::Expand(at) => match expand_edit(server, source, target, *at, cancel) {
                Some(Ok(edit)) => Ok(action(&[edit])),
                Some(Err(why)) => Err(format!("Can't expand this `rewrite repeatedly`: {why}")),
                None => Err(
                    "Can't expand this `rewrite repeatedly`: the check of the file doesn't get to it"
                        .to_string(),
                ),
            },
        }
    }
}

impl Main {
    /// The action offered for `action` in the document `uri`, to be worked
    /// out when it is picked; `None` where the last check knows that a split
    /// of the variable at `at` has no use.
    pub(super) fn offer(&self, uri: &Url, at: Position, action: Costly) -> Option<Value> {
        let version = self.searches.version(uri)?;
        if let Some(name) = action.variable() {
            let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
            if let Some((_, ws, place)) = locate(&nav, uri)
                && let Some(file) = ws.files.get(&place)
                && let Some(known) = pos::reference_at(file, &place, at.line, at.character)
                // The text may have moved on since that check.
                && known.kind == "local"
                && known.name == name
                && known.cases == Some(0)
            {
                return None;
            }
        }
        let title = action.title();
        let picked = Picked {
            uri: uri.clone(),
            version,
            action,
        };
        Some(json!({
            "title": title,
            "kind": "refactor.rewrite",
            "command": { "title": title, "command": WORK_OUT, "arguments": [picked] },
        }))
    }

    /// `workspace/executeCommand` of [`WORK_OUT`]. It is answered with null
    /// once the edit, or the message saying why there is none, was sent; an
    /// edit of the document meanwhile stops it, and nothing is sent.
    pub(super) fn work_out_request(&self, request: Request) {
        let id = request.id.clone();
        let picked = (request.params.get("arguments"))
            .and_then(|a| a.get(0))
            .and_then(|a| serde_json::from_value::<Picked>(a.clone()).ok());
        let Some(Picked {
            uri,
            version,
            action,
        }) = picked
        else {
            self.fail_request(id, ErrorCode::InvalidParams, "bad arguments".to_string());
            return;
        };
        if self.searches.version(&uri) != Some(version) {
            let why =
                "The file has changed since this action was listed: ask for the actions again";
            let _ = self.connection.sender.send(told(why));
            self.answer_null(id);
            return;
        }
        let target = self
            .search_target(&uri)
            .filter(|_| Settings::on(&self.settings.proof_search));
        let Some(target) = target else {
            self.answer_null(id);
            return;
        };
        let document_changes = self.document_changes;
        self.queue_search(id, &uri.clone(), PICKED, move |version| Search {
            uri,
            target,
            time_ms: None,
            kind: SearchKind::Picked {
                action,
                versioned: document_changes.then_some(version),
            },
        });
    }

    /// Takes the client's answer to an edit [`send`] sent it, if `id` is
    /// one: once it is applied, the cursor goes to the first new `?`.
    pub(super) fn edit_answered(&self, id: &RequestId, result: Option<&Value>) -> bool {
        let Some(place) = lock(&self.searches.edits_sent).remove(id) else {
            return false;
        };
        let applied = result.and_then(|r| r["applied"].as_bool()) == Some(true);
        if applied && self.show_document && !place.is_null() {
            let show = Request::new(
                RequestId::from(format!("{id}-cursor")),
                "window/showDocument".to_string(),
                json!({ "uri": place["uri"], "selection": place["range"], "takeFocus": true }),
            );
            let _ = self.connection.sender.send(show.into());
        }
        true
    }
}

/// What to send the client for `found`, the result of the picked action
/// that request `id` asked for ([`SearchKind::Picked`]).
pub(super) fn send(id: &RequestId, found: &Value, searches: &Searches) -> Vec<Message> {
    if let Some(why) = found["why"].as_str() {
        return vec![told(why)];
    }
    if found["edit"].is_null() {
        return Vec::new();
    }
    let edit_id = RequestId::from(format!("stitchwort-picked-{id}"));
    let cursor = found["command"]["arguments"][0].clone();
    lock(&searches.edits_sent).insert(edit_id.clone(), cursor);
    let apply = Request::new(
        edit_id,
        "workspace/applyEdit".to_string(),
        json!({ "label": found["title"], "edit": found["edit"] }),
    );
    vec![apply.into()]
}

fn told(why: &str) -> Message {
    Notification::new(
        "window/showMessage".to_string(),
        json!({ "type": MessageType::INFO, "message": why }),
    )
    .into()
}
