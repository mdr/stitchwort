//! `stitchwort dev verdicts FILE NAME`: what a definition's array changes
//! are charged and what they do, side by side: its time function, the
//! last-use analysis's verdict at each call that changes an array, and the
//! copies the machine makes when the file's `main` runs. For each helper
//! lifted out of it (`NAME.%match1`) too, whose body can't be seen in the
//! source as the analysis and the runtime read it.

use std::path::Path;
use std::process::ExitCode;

use stitchwort_core::DefId;
use stitchwort_driver::driver::Session;
use stitchwort_elab::consume::{Reason, Step, Verdict};
use stitchwort_syntax::Span;

pub(crate) fn command(file: &Path, name: &str) -> ExitCode {
    let mut session = crate::new_session(false);
    if !crate::load_file(&mut session, file, Some("checked")) {
        return ExitCode::FAILURE;
    }
    let Some(id) = crate::definition_named(&session, name) else {
        eprintln!(
            "error: there's no definition `{name}` in `{}`",
            file.display()
        );
        if let Some(full) = crate::definition_ending_in(&session, name) {
            eprintln!("  note: did you mean `{full}`?");
        }
        return ExitCode::FAILURE;
    };
    println!("{name}.time");
    match session.elab.time_function(id) {
        Ok(time) => println!("  {}", term_of(&session, time)),
        Err(d) => {
            println!("  none: {}", d.message);
            for label in &d.labels {
                println!("  {}", label.message);
            }
        }
    }
    for (id, name) in with_helpers(&session, name) {
        println!("\n{name}, as it is analysed and run");
        println!("  {}", term_of(&session, id));
        println!("  array changes:");
        let verdicts = match session.elab.consume_verdicts_of(id) {
            Ok(verdicts) => verdicts,
            Err(e) => {
                println!("    not known: {e}");
                continue;
            }
        };
        if verdicts.is_empty() {
            println!("    none");
        }
        for verdict in &verdicts {
            println!("    {}", shown(&session, verdict));
        }
    }
    println!("\nthe machine's copies");
    machine(&mut session, name)
}

/// `name` and the helpers lifted out of it, in the order they were made,
/// without those of its time function.
fn with_helpers(session: &Session, name: &str) -> Vec<(DefId, String)> {
    let helpers = format!("{name}.%");
    (session.elab.ev().env.defs().iter().enumerate())
        .map(|(i, def)| (DefId(i), def.path().to_string()))
        .filter(|(_, path)| path == name || path.starts_with(&helpers))
        .filter(|(_, path)| !path.ends_with(".time") && !path.ends_with(".failTime"))
        .collect()
}

/// What the runtimes run for the definition `id`, as a core term on a line.
fn term_of(session: &Session, id: DefId) -> String {
    let g = session.elab.ev();
    let def = g.def(id);
    match def.own_run_body().or(def.body()) {
        Some(body) => stitchwort_core::pretty::term_core(&g, &[], body, false),
        None => "(no body)".into(),
    }
}

/// A verdict on a line: where the call is, what it calls and whether the
/// array it changes is copied.
fn shown(session: &Session, verdict: &Verdict) -> String {
    let at = |span: Span| {
        let text = &session.sources.get(span.file).text;
        let (line, column) = stitchwort_driver::at::position_at(text, span.start as usize);
        format!("{}:{}", line + 1, column + 1)
    };
    let g = session.elab.ev();
    let path: String = (verdict.path.iter())
        .map(|step| match step {
            Step::Field(j) => format!(", field {}", j + 1),
            Step::Ctor(c, j) => format!(", constructor {}'s field {}", c + 1, j + 1),
            Step::Items => ", its items".into(),
        })
        .collect();
    let mut line = format!(
        "{} {} (parameter {}{path}): ",
        at(verdict.site),
        g.def(verdict.callee).path(),
        verdict.param + 1,
    );
    line += match verdict.reason {
        Reason::Fresh => "in place, a new array",
        Reason::LastUse => "in place, its last use",
        Reason::UsedLater => "a copy, it is used again",
        Reason::Captured => "a copy, a lambda holds it",
        Reason::LiveRecord => "a copy, its record is used again",
        Reason::Unread => "a copy, it was read before and never used",
        Reason::Constant => "a copy, it is a constant",
        Reason::UnknownCallback => "a copy, the function given it may not hand it over",
        Reason::FieldFunction => "charged a copy, who calls it isn't known",
        Reason::NotOwned => "a copy, it may be shared",
    };
    if let Some(other) = verdict.at {
        line += &format!(" ({})", at(other));
    }
    if verdict.quiet {
        line += " where a caller shares it";
    }
    line
}

/// Runs the file's `main` on the machine and prints the copies `name` and
/// its helpers made, then the others'.
fn machine(session: &mut Session, name: &str) -> ExitCode {
    let main = match session.main() {
        Ok(main) => main,
        Err(_) => {
            println!("  not counted: the file has no `main` to run");
            return ExitCode::SUCCESS;
        }
    };
    let sampling = stitchwort_rt::profile::Sampling::EachEntry;
    let (result, profile) = session.run_main_fast_profiling_on(
        &main,
        sampling,
        &mut std::io::empty(),
        &mut std::io::sink(),
        &mut stitchwort_cli::run::NoTerminal,
        |_| {},
    );
    if let Err(e) = result {
        println!("  not all counted, `main` stopped:");
        crate::report(&session.sources, &[e.diagnostic(&main)]);
    }
    let Some(copies) = profile.and_then(|profile| profile.copies()) else {
        return ExitCode::FAILURE;
    };
    let helpers = format!("{name}.%");
    let (own, others): (Vec<_>, Vec<_>) =
        (copies.sites.iter()).partition(|(site, ..)| site == name || site.starts_with(&helpers));
    if own.is_empty() {
        println!("  {name}: none under its name; those of a call inlined are its caller's");
    }
    for (site, count, elements) in own.into_iter().chain(others) {
        println!("  {site}: {count}, of {elements} elements in all");
    }
    ExitCode::SUCCESS
}
