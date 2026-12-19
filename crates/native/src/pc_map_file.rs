//! `STITCHWORT_NATIVE_PC_MAP=FILE`: where each body's machine code sits in
//! this process, and which bytecode instruction each stretch of it is, so
//! that the addresses a profiler's samples show (macOS `sample`) can be
//! turned into a body and an instruction (`dev/native_annotate.py`).
//!
//! The variable makes [`n1::compile`](crate::n1::compile) record
//! [`Options::pc_map`](crate::n1::Options::pc_map) (and so skip the code
//! cache, which holds code compiled earlier and has no map) and write the
//! file once the code is finalised. Unset, nothing here runs. The code is
//! the same either way.
//!
//! The file is text, one record per line, fields separated by single
//! spaces (a body's symbol and an instruction's `Debug` text contain none
//! the reader needs to split on: they come last):
//!
//! - `B START SIZE SYMBOL`: a body (or one `/partN` of a large one) whose
//!   code occupies `START..START+SIZE`, `START` in hex with `0x`, as it is
//!   in memory in this run;
//! - `I PC TEXT`: instruction `PC` of the body above, as `Debug` prints it;
//! - `S FROM TO PC PART`: bytes `FROM..TO`, offsets from the body's
//!   `START`, are `PART` (`Part::name`) of instruction `PC` (`-` for none).
//!
//! A later compile in the same process overwrites the file.

use std::fmt::Write as _;

use cranelift_jit::JITModule;
use cranelift_module::{FuncOrDataId, Module};

use crate::n1::{BodyMap, Options};

/// The variable naming the file.
pub(crate) const VARIABLE: &str = "STITCHWORT_NATIVE_PC_MAP";

/// `options`, with the map switched on when the variable is set.
pub(crate) fn with_env(options: Options) -> Options {
    Options {
        pc_map: options.pc_map || std::env::var_os(VARIABLE).is_some(),
        ..options
    }
}

/// The file's text for `maps`, whose bodies are defined and finalised in
/// `module`.
pub(crate) fn render(module: &JITModule, maps: &[BodyMap]) -> String {
    let mut out = String::new();
    for body in maps {
        let Some(FuncOrDataId::Func(id)) = module.declarations().get_name(&body.symbol) else {
            continue;
        };
        let start = module.get_finalized_function(id);
        let _ = writeln!(out, "B {start:p} {} {}", body.size, body.symbol);
        for (pc, instr) in body.instrs.iter().enumerate() {
            let _ = writeln!(out, "I {pc} {instr}");
        }
        for s in &body.stretches {
            match s.pc {
                Some(pc) => {
                    let _ = writeln!(out, "S {} {} {pc} {}", s.start, s.end, s.part.name());
                }
                None => {
                    let _ = writeln!(out, "S {} {} - {}", s.start, s.end, s.part.name());
                }
            }
        }
    }
    out
}

/// Writes the map to the file the variable names, if it is set. A failure
/// is said on stderr and doesn't stop the run.
pub(crate) fn write_if_requested(module: &JITModule, maps: Option<&[BodyMap]>) {
    let (Some(path), Some(maps)) = (std::env::var_os(VARIABLE), maps) else {
        return;
    };
    if let Err(e) = std::fs::write(&path, render(module, maps)) {
        eprintln!(
            "warning: can't write {}: {e}",
            std::path::Path::new(&path).display()
        );
    }
}
