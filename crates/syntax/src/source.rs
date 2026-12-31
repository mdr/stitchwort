use std::ops::Range;

/// Identifies a file within a [`SourceMap`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FileId(u32);

impl FileId {
    /// The file of text parsed only to be elaborated and thrown away, never
    /// in any [`SourceMap`]: what is noted at its spans belongs to no real
    /// file.
    pub const SCRATCH: FileId = FileId(u32::MAX);

    /// Its position in the [`SourceMap`] it came from.
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A byte range within one source file.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

thread_local! {
    /// Whether spans print as `_` in debug output, for comparing syntax
    /// trees without their positions ([`crate::equivalence`]).
    pub(crate) static HIDE_SPANS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// A file and a position in it: spans there from that position on
    /// print as offsets from it ([`crate::equivalence::value_layout`]).
    pub(crate) static SPANS_FROM: std::cell::Cell<Option<(FileId, u32)>> =
        const { std::cell::Cell::new(None) };
}

impl std::fmt::Debug for Span {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if HIDE_SPANS.with(std::cell::Cell::get) {
            return f.write_str("_");
        }
        if let Some((file, origin)) = SPANS_FROM.with(std::cell::Cell::get)
            && file == self.file
            && origin <= self.start
        {
            return write!(f, "@{}..{}", self.start - origin, self.end - origin);
        }
        f.debug_struct("Span")
            .field("file", &self.file)
            .field("start", &self.start)
            .field("end", &self.end)
            .finish()
    }
}

impl Span {
    /// For placeholders that are never shown.
    pub const NOWHERE: Span = Span {
        file: FileId(0),
        start: 0,
        end: 0,
    };

    pub fn new(file: FileId, start: u32, end: u32) -> Self {
        debug_assert!(start <= end, "span start {start} is after end {end}");
        Span { file, start, end }
    }

    /// An empty span at `offset`, for pointing at a position rather than a range.
    pub fn point(file: FileId, offset: u32) -> Self {
        Span::new(file, offset, offset)
    }

    /// The smallest span covering both `self` and `other` (which must be in the same file).
    pub fn to(self, other: Span) -> Span {
        Span::new(
            self.file,
            self.start.min(other.start),
            self.end.max(other.end),
        )
    }

    pub fn range(self) -> Range<usize> {
        self.start as usize..self.end as usize
    }
}

/// Whether `STITCHWORT_BIG_READBACK` is set, read once: then each
/// [`SourceMap::add`] also copies the file into a table of the thread's, so that
/// [`describe_span`] can say where a span is without the source map (the
/// elaborator doesn't have it). Unset, `add` pays one cached read.
fn describing() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    RECORDING.load(std::sync::atomic::Ordering::Relaxed)
        || *ON.get_or_init(|| {
            crate::env_flag::env_flag("STITCHWORT_BIG_READBACK")
                || crate::env_flag::env_flag("STITCHWORT_RETRY_METRICS")
                || crate::env_flag::env_flag("STITCHWORT_COUNT_COMPUTED_CALLS")
                || crate::env_flag::env_flag("STITCHWORT_TRACE_CASES")
                || crate::env_flag::env_flag("STITCHWORT_TRACE_ERRORS")
                || crate::env_flag::env_flag("STITCHWORT_TRACE_NEAR")
                || crate::env_flag::env_flag("STITCHWORT_TRACE_DECIDE")
        })
}

static RECORDING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Makes every [`SourceMap::add`] from now on record its file for
/// [`describe_span`], as `STITCHWORT_BIG_READBACK` does. For a host that
/// prints "still checking" notes, which name where a retried error was.
/// Spans carry only an index, so where a thread has several source maps a
/// span may be described in the wrong file; the text shown beside the
/// position is then the tell. Each thread has its own table, since each
/// worker of a parallel check has its own source map.
pub fn record_sources() {
    RECORDING.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Records the files of `sources` for this thread, if files are recorded
/// ([`record_sources`]): for a thread that goes back to a source map after
/// adding files to another.
pub fn record_files_of(sources: &SourceMap) {
    if !describing() {
        return;
    }
    DESCRIBED.with_borrow_mut(|files| {
        files.resize_with(files.len().max(sources.files.len()), Default::default);
        for (recorded, file) in files.iter_mut().zip(&sources.files) {
            if recorded.name != file.name || recorded.text != file.text {
                *recorded = std::sync::Arc::new(SourceFile {
                    name: file.name.clone(),
                    text: file.text.clone(),
                });
            }
        }
    });
}

thread_local! {
    /// Each file this thread added since recording began, by [`FileId`]
    /// index: the latest added at an index. Only messages read it.
    static DESCRIBED: std::cell::RefCell<Vec<std::sync::Arc<SourceFile>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// The files this thread has recorded ([`record_sources`]), for a report
/// made on another thread: cheap to keep, as the files are shared.
#[derive(Clone, Debug, Default)]
pub struct RecordedSources(Vec<std::sync::Arc<SourceFile>>);

/// What this thread has recorded so far.
pub fn recorded_sources() -> RecordedSources {
    RecordedSources(DESCRIBED.with_borrow(Clone::clone))
}

impl RecordedSources {
    /// The source map the files came from, for showing diagnostics.
    pub fn to_source_map(&self) -> SourceMap {
        let files = (self.0.iter())
            .map(|file| SourceFile {
                name: file.name.clone(),
                text: file.text.clone(),
            })
            .collect();
        SourceMap { files }
    }

    /// Every file recorded.
    pub fn files(&self) -> impl Iterator<Item = FileId> {
        (0..self.0.len() as u32).map(FileId)
    }

    /// The file `id`, if it is known.
    pub fn file(&self, id: FileId) -> Option<&SourceFile> {
        self.0.get(id.index()).map(|file| &**file)
    }

    /// Where `span` starts, as `file:line:col`; `None` if its file isn't
    /// known.
    pub fn place(&self, span: Span) -> Option<String> {
        self.0.get(span.file.index())?.place(span)
    }
}

/// `file:line:col` and the first line of the span's text (cut to 60
/// characters), for `STITCHWORT_BIG_READBACK`'s report. `None` when the
/// variable was unset or the file is unknown.
pub fn describe_span(span: Span) -> Option<String> {
    let file = DESCRIBED.with_borrow(|files| files.get(span.file.index()).cloned())?;
    let place = file.place(span)?;
    let start = (span.start as usize).min(file.text.len());
    let rest = file.text.get(start..)?;
    let end = (span.end as usize).saturating_sub(start).min(rest.len());
    let shown: String = rest
        .get(..end)
        .unwrap_or(rest)
        .lines()
        .next()
        .unwrap_or("")
        .chars()
        .take(60)
        .collect();
    Some(format!("{place}  {shown}"))
}

#[derive(Debug, Default)]
pub struct SourceFile {
    /// Display name used in diagnostics, e.g. a path relative to the project.
    pub name: String,
    pub text: String,
}

impl SourceFile {
    /// Where `span`, in this file, starts: `file:line:col`.
    fn place(&self, span: Span) -> Option<String> {
        let before = (self.text).get(..(span.start as usize).min(self.text.len()))?;
        let line = before.matches('\n').count() + 1;
        let col = before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
        Some(format!("{}:{line}:{col}", self.name))
    }
}

/// Every source file the compiler has seen, so diagnostics can show source excerpts.
#[derive(Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self::default()
    }

    /// The id the next file added gets.
    pub fn next_id(&self) -> FileId {
        FileId(u32::try_from(self.files.len()).expect("too many source files"))
    }

    pub fn add(&mut self, name: impl Into<String>, text: impl Into<String>) -> FileId {
        let id = FileId(u32::try_from(self.files.len()).expect("too many source files"));
        let (name, text) = (name.into(), text.into());
        if describing() {
            let index = self.files.len();
            DESCRIBED.with_borrow_mut(|files| {
                if files.len() <= index {
                    files.resize_with(index + 1, Default::default);
                }
                files[index] = std::sync::Arc::new(SourceFile {
                    name: name.clone(),
                    text: text.clone(),
                });
            });
        }
        self.files.push(SourceFile { name, text });
        id
    }

    pub fn get(&self, id: FileId) -> &SourceFile {
        &self.files[id.0 as usize]
    }

    pub fn iter(&self) -> impl Iterator<Item = (FileId, &SourceFile)> {
        (0..).map(FileId).zip(&self.files)
    }

    /// How many files there are.
    pub fn len(&self) -> usize {
        self.files.len()
    }

    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Forgets the files from the `len`th on, whose ids are then given out
    /// again: for a session rewound to before they were added.
    pub fn truncate(&mut self, len: usize) {
        self.files.truncate(len);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn files_are_retrievable_by_id() {
        let mut sources = SourceMap::new();
        let a = sources.add("a.sw", "one");
        let b = sources.add("b.sw", "two");

        assert_eq!(sources.get(a).text, "one");
        assert_eq!(sources.get(b).name, "b.sw");
        assert_eq!(
            sources.iter().map(|(id, _)| id).collect::<Vec<_>>(),
            vec![a, b]
        );
    }
}
