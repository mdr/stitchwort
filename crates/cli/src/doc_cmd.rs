//! `stitchwort doc NAME` (SW-1019, docs/proposals/documentation.md §5.3):
//! loads what the name needs and prints [`stitchwort_driver::doc`]'s report.
//!
//! The name is resolved, and the header, doc and examples found, from
//! parsing alone. The elaborated type and the theorems need a check, through
//! the check cache, so `--theorems 0` skips it (D2152). For a name of the
//! program only its namespace and the namespaces that use it are checked and
//! searched (D2146); for a library name, the library alone.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde::Serialize;
use stitchwort_cli::project::{self, Analysis, DiskFiles, Target, analyse, project_sources};
use stitchwort_driver::doc::{
    Decls, Input, Kind, Matches, Resolution, Within, equation_owner, render_coverage,
    render_equation, render_matches, render_namespace, render_text,
};
use stitchwort_driver::driver::Session;
use stitchwort_driver::search::Scope;
use stitchwort_syntax::{SourceMap, parse_namespace_line};

use super::{
    CacheArgs, discard, file_mode_context, limit_proof_time, locate_project, new_session,
    out_of_time_summary, report, unchecked_summary, use_cache,
};

/// What `doc` was asked.
pub(super) struct Args<'a> {
    pub name: &'a str,
    pub file: Option<&'a Path>,
    /// `--coverage`: the namespaces asked for (none: the default).
    pub coverage: Option<&'a [String]>,
    pub project: Option<&'a Path>,
    pub json: bool,
    /// `--list`: with `--coverage`, list a project's declarations with no doc.
    pub list: bool,
    /// How many theorems to show; 0: none, and no check.
    pub theorems: usize,
    pub cache: &'a CacheArgs,
}

/// A file given on the command line, read.
struct FileArg<'a> {
    path: &'a Path,
    text: String,
}

/// The program `doc` looks in.
struct Program {
    name: String,
    dir: PathBuf,
    analysis: Analysis,
}

pub(super) fn doc(args: &Args) -> ExitCode {
    let mut session = new_session(false);
    let explicit = args.project.is_some() || args.file.is_some();
    // What the name may be: the library, and the file or the project.
    let mut file: Option<FileArg> = None;
    let mut program: Option<Program> = None;
    let mut inputs: Vec<Input> = Vec::new();
    match args.file {
        Some(path) => {
            let text = match std::fs::read_to_string(path) {
                Ok(text) => text,
                Err(err) => {
                    eprintln!("error: can't read {}: {err}", path.display());
                    return ExitCode::from(2);
                }
            };
            let mut scratch = SourceMap::new();
            let id = scratch.add(path.display().to_string(), text.as_str());
            inputs.push(Input {
                display: path.display().to_string(),
                text: text.clone(),
                // A file without a `namespace` line is in `Main`.
                namespace: Some(
                    parse_namespace_line(id, &text, session.elab.options.limits.stack)
                        .ok()
                        .flatten()
                        .map_or_else(|| "Main".to_string(), |line| line.path.text),
                ),
            });
            use_cache(&mut session, args.cache, Path::new("."));
            file = Some(FileArg { path, text });
        }
        None => {
            let found = match args.project {
                Some(_) => locate_project(args.project, "document", "doc NAME hello.sw"),
                None => {
                    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
                    project::find_project(&cwd)
                        .and_then(|dir| locate_project(Some(&dir), "document", ""))
                }
            };
            match found {
                Some(found) => {
                    use_cache(&mut session, args.cache, &found.dir);
                    let files = DiskFiles {
                        root: found.dir.clone(),
                    };
                    let read = project_sources(&files, &found.name, &mut session.sources);
                    let analysis = read.map(|sources| analyse(&mut session, &found.name, sources));
                    match analysis {
                        Ok(analysis) if analysis.diagnostics.is_empty() => {
                            for ns in &analysis.namespaces {
                                for &id in &ns.files {
                                    let f = session.sources.get(id);
                                    inputs.push(Input {
                                        display: f.name.clone(),
                                        text: f.text.clone(),
                                        namespace: Some(ns.name.clone()),
                                    });
                                }
                            }
                            program = Some(Program {
                                name: found.name,
                                dir: found.dir,
                                analysis,
                            });
                        }
                        // A project asked for that doesn't read is an error;
                        // one found from the folder is left out.
                        Ok(analysis) if explicit => {
                            report(&session.sources, &analysis.diagnostics);
                            return ExitCode::from(2);
                        }
                        Err(diagnostics) if explicit => {
                            report(&session.sources, &diagnostics);
                            return ExitCode::from(2);
                        }
                        _ => eprintln!(
                            "note: the project in this folder doesn't read: only the library is looked in (`stitchwort check` shows why)"
                        ),
                    }
                }
                None if args.project.is_some() => return ExitCode::from(2),
                None => use_cache(&mut session, args.cache, Path::new(".")),
            }
        }
    }

    let decls = Decls::new(inputs, session.elab.options.limits.stack);
    if let Some(names) = args.coverage {
        let code = coverage(&decls, names, program.is_some(), args);
        discard(session);
        return code;
    }
    let resolution = decls.resolve(args.name);
    let code = answer(&mut session, &decls, &resolution, args, file, program);
    discard(session);
    code
}

/// `--coverage` (SW-1025): from parsing alone, never fails for what it
/// finds; a name that isn't a namespace is an error (2).
fn coverage(decls: &Decls, names: &[String], program: bool, args: &Args) -> ExitCode {
    let report = if names.is_empty() {
        decls.default_coverage(program)
    } else {
        let mut found: Vec<String> = Vec::new();
        for name in names {
            let namespaces = decls.resolve(name).namespaces;
            if namespaces.is_empty() {
                eprintln!(
                    "error: `{name}` is not a namespace (`stitchwort doc {name}` shows what it is)"
                );
                return ExitCode::from(2);
            }
            for ns in namespaces {
                if !found.contains(&ns) {
                    found.push(ns);
                }
            }
        }
        decls.coverage(&found)
    };
    emit(args, || render_coverage(&report, args.list), &report, true);
    ExitCode::SUCCESS
}

/// Prints a report as JSON, with `ok` (whether the run succeeds) added, or
/// as the text made from it.
fn emit<T: Serialize>(args: &Args, text: impl FnOnce() -> String, value: &T, ok: bool) {
    if args.json {
        let mut value = serde_json::to_value(value).expect("a doc report serialises");
        if let Some(object) = value.as_object_mut() {
            object.insert("ok".into(), ok.into());
        }
        println!("{value}");
    } else {
        print!("{}", text());
    }
}

/// Prints what `name` resolved to, checking what its report needs.
fn answer(
    session: &mut Session,
    decls: &Decls,
    resolution: &Resolution,
    args: &Args,
    file: Option<FileArg>,
    program: Option<Program>,
) -> ExitCode {
    // A generated equation (`f.eq2`) has no entry of its own: it is looked
    // for through the definition it is made for. What is made with a type
    // (a record's `T.ext`, an enumeration's `T.after`) is looked for through
    // the type the same way.
    let owner_resolution;
    let mut equation = None;
    let mut generated: Option<&str> = None;
    let mut resolution = resolution;
    if resolution.entries.is_empty() && resolution.namespaces.is_empty() {
        if let Some(owner) = equation_owner(args.name) {
            let found = decls.resolve(owner);
            if let [i] = found.entries[..]
                && decls.entry(i).kind == Kind::Definition
            {
                equation = Some(args.name[owner.len()..].to_string());
                owner_resolution = found;
                resolution = &owner_resolution;
            }
        } else if let Some((owner, member)) = args.name.rsplit_once('.')
            && stitchwort_elab::made_with_a_type(member)
        {
            let found = decls.resolve(owner);
            if let [i] = found.entries[..]
                && decls.entry(i).kind == Kind::Type
            {
                generated = Some(member);
                owner_resolution = found;
                resolution = &owner_resolution;
            }
        }
    }
    let (entries, namespaces) = (&resolution.entries, &resolution.namespaces);
    if entries.len() > 1 || (entries.is_empty() && namespaces.len() > 1) {
        let matches = Matches {
            version: 1,
            matches: entries.iter().map(|&i| decls.found(i)).collect(),
            namespaces: namespaces.clone(),
            closest: Vec::new(),
        };
        emit(
            args,
            || render_matches(args.name, &matches),
            &matches,
            false,
        );
        return ExitCode::from(2);
    }
    let Some(&index) = entries.first() else {
        if let Some(ns) = namespaces.first() {
            let listing = decls.namespace(ns);
            emit(args, || render_namespace(&listing), &listing, true);
            return ExitCode::SUCCESS;
        }
        let matches = Matches {
            version: 1,
            matches: Vec::new(),
            namespaces: Vec::new(),
            closest: (decls.closest(args.name).into_iter())
                .map(|i| decls.found(i))
                .collect(),
        };
        emit(
            args,
            || render_matches(args.name, &matches),
            &matches,
            false,
        );
        return ExitCode::FAILURE;
    };

    // Where examples and theorems are looked for (D2146).
    let entry = decls.entry(index);
    let dependents: Option<Vec<String>> = match (decls.namespace_of(index), &program) {
        (Some(ns), Some(p)) => Some(project::dependents(&p.analysis, ns)),
        _ => None,
    };
    // A library name is looked for in the library alone, unless a project or
    // a file was named on the command line.
    let with_project = args.project.is_some() || args.file.is_some();
    let within = match &dependents {
        Some(names) => Within {
            std: false,
            project: true,
            namespaces: Some(names.iter().cloned().collect::<BTreeSet<_>>()),
        },
        None => Within {
            std: true,
            project: with_project,
            namespaces: None,
        },
    };
    let mut result = decls.report(index, &within);

    // The elaborated type and the theorems need the check (D2152). A
    // project record's members include its generated `T.ext`, which the
    // check says whether the record has.
    let checkable = !matches!(
        entry.kind,
        Kind::Type | Kind::Interface | Kind::Ability | Kind::Rules
    );
    let record = decls.is_record(index);
    let list_ext = record && !decls.is_std(index);
    if (args.theorems > 0 || equation.is_some() || generated.is_some() || list_ext)
        && (checkable || generated.is_some() || list_ext)
    {
        let mut extra = String::new();
        if let Some(names) = &dependents {
            for ns in names {
                extra.push_str(&format!(" --in {ns}"));
            }
        }
        if let Some(project) = args.project {
            extra.push_str(&format!(" --project {}", project.display()));
        }
        if let Some(file) = &file {
            extra.push_str(&format!(" {}", file.path.display()));
        }
        let loaded = load(
            session,
            file.as_ref(),
            program,
            dependents.as_deref(),
            with_project,
        );
        let scope = match loaded {
            Ok(scope) => scope,
            Err(code) => return code,
        };
        if let Some(member) = generated {
            let Some(made) = session.generated_member(&entry.path, member) else {
                let matches = Matches {
                    version: 1,
                    matches: Vec::new(),
                    namespaces: Vec::new(),
                    closest: (decls.closest(args.name).into_iter())
                        .map(|i| decls.found(i))
                        .collect(),
                };
                emit(
                    args,
                    || render_matches(args.name, &matches),
                    &matches,
                    false,
                );
                return ExitCode::FAILURE;
            };
            let report = decls.generated_report(index, &made);
            emit(args, || render_text(&report, true), &report, true);
            return ExitCode::SUCCESS;
        }
        if list_ext && let Some(ext) = session.generated_ext(&entry.path) {
            result.members.push(decls.ext_member(index, &ext));
        }
        if checkable {
            if let Some(suffix) = &equation {
                let name = format!("{}{suffix}", entry.path);
                return match session.equation_named(&name) {
                    Ok(Some(found)) => {
                        emit(args, || render_equation(&found), &found, true);
                        ExitCode::SUCCESS
                    }
                    Ok(None) => {
                        eprintln!(
                            "error: `{}` has no generated equation `{suffix}`",
                            args.name
                        );
                        ExitCode::FAILURE
                    }
                    Err(d) => {
                        eprintln!("error: the equations couldn't be listed: {}", d.message);
                        ExitCode::FAILURE
                    }
                };
            }
            result.ty = session.declared_type(&entry.path);
            let unchecked = unchecked_note(session, &entry.path, decls.namespace_of(index));
            let own = matches!(unchecked, Some(Unchecked::Itself(_)));
            if let Some(Unchecked::Itself(note) | Unchecked::Neighbours(note)) = unchecked {
                result.warnings.push(note);
            }
            // Nothing that mentions a declaration that didn't check has
            // checked either, and a search for it would not find the name.
            if entry.kind == Kind::Definition && !own {
                let names = dependents.clone().unwrap_or_default();
                let bare = (decls.namespace_of(index))
                    .and_then(|ns| entry.path.strip_prefix(ns)?.strip_prefix('.'));
                let found = session.theorems_about(
                    decls,
                    (&entry.path, bare),
                    &names,
                    &scope,
                    args.theorems,
                    &extra,
                );
                match found {
                    Ok((theorems, warnings)) => {
                        result.theorems = Some(theorems);
                        result.warnings.extend(warnings);
                    }
                    Err(d) => result
                        .warnings
                        .push(format!("the theorems couldn't be searched: {}", d.message)),
                }
                result.time_bounds = stitchwort_driver::cost_bounds::time_bounds(&session.elab)
                    .remove(&entry.path)
                    .unwrap_or_default();
                match session.equations_of(&entry.path, &extra) {
                    Ok(equations) => result.equations = equations,
                    Err(d) => result
                        .warnings
                        .push(format!("the equations couldn't be listed: {}", d.message)),
                }
            }
        }
    }
    // A type that is a namespace too: its listing follows.
    if matches!(entry.kind, Kind::Type | Kind::Interface | Kind::Ability)
        && let Some(ns) = namespaces.iter().find(|ns| **ns == entry.path)
    {
        result.namespace = Some(decls.namespace(ns));
    }
    emit(
        args,
        || render_text(&result, args.theorems > 0),
        &result,
        true,
    );
    ExitCode::SUCCESS
}

/// What didn't check of what `doc` was asked about.
enum Unchecked {
    /// The declaration: it has an error, or uses one that has.
    Itself(String),
    /// Others of its namespace, whose theorems aren't listed.
    Neighbours(String),
}

/// The line saying that `path`, or something else in its namespace
/// `namespace`, didn't check in the load just made; `None` if all did.
fn unchecked_note(session: &Session, path: &str, namespace: Option<&str>) -> Option<Unchecked> {
    let failed = session.elab.failed_decls();
    if let Some(f) = failed.iter().find(|f| f.full_name() == path) {
        if f.own {
            return Some(Unchecked::Itself(format!(
                "`{path}` has an error, so no theorem about it has checked"
            )));
        }
        let place = f
            .error_at
            .map(|span| {
                let (file, line) = stitchwort_driver::render::location(&session.sources, span);
                format!(" ({file}:{line})")
            })
            .unwrap_or_default();
        return Some(Unchecked::Itself(format!(
            "`{path}` isn't checked: it relies on `{}`, which has an error{place}, so no \
             theorem about it has checked",
            f.root
        )));
    }
    let namespace = namespace?;
    let there = failed.iter().filter(|f| f.namespace == namespace).count();
    let declarations = match there {
        0 => return None,
        1 => "1 declaration".to_string(),
        n => format!("{n} declarations"),
    };
    Some(Unchecked::Neighbours(format!(
        "{declarations} of `{namespace}`, where `{path}` is, didn't check: theorems among them \
         aren't listed"
    )))
}

/// Loads what the program needs: the namespaces of `dependents` (D2146), or
/// all of them when the name is the library's and a project was named, or the
/// file; and the whole library, but for a name with `dependents`. Returns the scope to search in, or the
/// exit code if it can't be loaded.
fn load(
    session: &mut Session,
    file: Option<&FileArg>,
    program: Option<Program>,
    dependents: Option<&[String]>,
    with_project: bool,
) -> Result<Scope, ExitCode> {
    limit_proof_time(session);
    let scope = if let Some(file) = file {
        let context = file_mode_context(file.path, &file.text, "documented");
        let folder = file
            .path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        if let Some(name) = file.path.file_name().and_then(|n| n.to_str()) {
            session.include_in_folder(
                std::rc::Rc::new(DiskFiles {
                    root: folder.to_path_buf(),
                }),
                name,
            );
        }
        if let Err(diagnostics) =
            session.load_file(&file.path.display().to_string(), &file.text, context)
        {
            unchecked_summary(&session.sources, &diagnostics, "the file");
            out_of_time_summary(session, "the file");
        }
        std::mem::take(&mut session.warnings);
        Scope::File
    } else if let Some(program) = program
        && (dependents.is_some() || with_project)
    {
        session.include_from(std::rc::Rc::new(DiskFiles {
            root: program.dir.clone(),
        }));
        let (target, names) = match dependents {
            Some(roots) => (
                Target::Namespaces(roots.to_vec()),
                project::closure(&program.analysis, roots),
            ),
            None => (
                Target::Everything,
                (program.analysis.namespaces.iter())
                    .map(|ns| ns.name.clone())
                    .collect(),
            ),
        };
        match session.load_analysis(&program.name, program.analysis, &target) {
            Ok(_) => {
                std::mem::take(&mut session.warnings);
            }
            Err(diagnostics) => {
                unchecked_summary(&session.sources, &diagnostics, "the project");
                out_of_time_summary(session, "the project");
            }
        }
        session.elab.leave_namespace();
        Scope::Project(names)
    } else {
        Scope::Project(Vec::new())
    };
    // No theorem of the library mentions a program's name, so a search for one
    // needs no more of the library than the program has loaded.
    if dependents.is_none()
        && let Err(diagnostics) = session.elab.load_all_libraries()
    {
        report(&session.sources, &diagnostics);
        return Err(ExitCode::from(2));
    }
    Ok(scope)
}
