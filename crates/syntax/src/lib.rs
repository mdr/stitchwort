//! Surface syntax for Stitchwort: source files, spans, diagnostics, the lexer,
//! the parser and the surface syntax tree.

#[cfg(test)]
use stitchwort_test_alloc as _;

mod article;
pub mod ast;
mod diagnostic;
mod dictionary;
pub mod docs;
pub mod env_flag;
pub mod equivalence;
mod lexer;
pub mod lower;
mod negation;
pub mod origin;
mod parser;
mod source;
pub mod stack;
pub mod tree;

pub use article::{a_type, article};
pub use diagnostic::{
    AlternativeError, BuildSite, COMPUTES_TO_LIMIT, CasesFailure, Counterexample, Detail,
    Diagnostic, DiagnosticData, DidNotApply, FalseOf, GoalData, Hypothesis, Kind, Label, Limit,
    MissingCases, MissingWords, NestedArm, PerformedAt, RefusedAbility, RowClash, Severity,
    SuggestedImport, Unavoidable, computes_to_shown,
};
pub use dictionary::dictionary_name;
/// The token stream, for tools that edit source text at token spans.
pub use lexer::{
    Comment, Lexed, Tok, Token, Trivia, UNICODE_ALIASES, keywords, lex, lex_recovering,
    lex_recovering_with_trivia, lex_with_bars, lex_with_trivia, literals_of,
};
pub use negation::{
    argument_bang, argument_minus, argument_prefix, closes_operand, negative_numeral,
    opens_argument, opens_atom,
};
pub use parser::{
    DEFAULT_STACK, MAX_UNIVERSE_LEVEL, NESTED_MATCH_NOTE, ROW_AS_RECORD, ROW_AS_RECORD_NOTE,
    decl_ranges, extension_item, or_rows_note, parse_expression, parse_expression_tree,
    parse_expression_within, parse_module, parse_module_and_tree, parse_module_recovering,
    parse_module_within, parse_namespace_line, parse_result_type_within, parse_tree, record_braces,
};
pub use source::{
    FileId, RecordedSources, SourceFile, SourceMap, Span, describe_span, record_files_of,
    record_sources, recorded_sources,
};
