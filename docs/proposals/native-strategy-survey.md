# Native compile strategy: a survey before optimising

**Status:** survey and recommendation, 12 December 2026 (SW-6650, a Fable
paper lane). Nothing was built or run; no benchmark was re-measured. Matt's
request: "look at our native compile strategy and compare it with other
languages. Have we picked the right architecture for performance, what
alternative strategies might we have considered. I'd like to do a survey
before committing to native compiler optimisation." Decisions are at the
[end](#7-decisions-for-matt) (D4057 to D4060).

This builds on, and doesn't repeat, the October survey in
[native-compilation.md](native-compilation.md) §2 and §5 (which chose
Cranelift), [native-only.md](native-only.md) §1 (effect strategies),
[compiled-handler-dispatch.md](compiled-handler-dispatch.md) "Prior art",
[compact-values.md](compact-values.md),
[../research/lean-runtime-speed.md](../research/lean-runtime-speed.md) and
the closing record of the November speed work,
[../reviews/SW-2295-comparative-speed.md](../reviews/SW-2295-comparative-speed.md).

Claims are marked:
- **[measured]**: a number from one of our reports, cited. The newest
  native-speed measurements are from 7 to 10 November; nothing since.
- **[read]**: seen in this repository's code or notes.
- **[cited]**: from an outside source that was fetched and read for this
  survey (by two research agents; the link is the page or paper they
  opened). Benchmarks in papers are the authors' own choice of programs.
- **[estimated]**: my reasoning from the measured and cited numbers, shown.
- **[unverified]**: could not be confirmed in a fetched source; listed again
  in [§8](#8-what-could-not-be-verified).

## 0. Summary

**The question.** Before spending a push on "native compiler optimisation":
is the architecture right, and where would the speed actually come from?

**Short answer.** The architecture is the right family, and the code
generator is not what is slow. The gap to the fastest comparable language
is in the layer *before* the code generator, which we deliberately kept
thin. That is where a push should go.

**What we have.** Checked programs are erased, simplified a little, and
compiled to register bytecode with reference counting, moves and in-place
reuse decided in it. The machine interprets that bytecode; native code is
the *same bytecode* translated body by body with Cranelift, calling the same
Rust runtime. Effects are data on the heap run by a loop. This is the family
Lean 4, Koka and Roc belong to (their own reference-counted runtime, reuse in
place, straight to machine code), not the family that borrows another
language's runtime (Idris 2 on Chez Scheme, Agda on GHC, Rocq on OCaml).

**Where we stand [measured, 10 Nov].** Native code beats CPython overall
(1.01× over 15 programs; 0.31× on the five non-AoC programs) and is 5 to 8
times slower than compiled Lean (7.67× on the ten core programs, 2.60× on the
wide five). An earlier run counted 11.3 times Lean's *instructions*: the gap
is work done, not waiting for memory.

**Where the time goes [measured, 7-8 Nov profiles].** The program's own
generated code is 21 to 50% of a native run. The rest is the allocator (20
to 38%) and the Rust runtime (25 to 46% on most programs: generic calls of
function values, the effect loop, walking structures to free them). On the
two parsing programs the parsers' own code is 13%.

**What that means for a backend change [estimated].** A better code
generator (C through clang, or LLVM) only speeds up the generated-code
share. If it made that code 1.3 times faster, a typical program would run
1.05 to 1.12 times faster; even 2 times faster code gives 1.12 to 1.3
times. Other compilers' own numbers say the same about this kind of code:
GHC's simple native generator and its LLVM backend show "little difference"
on ordinary Haskell programs, and CompCert's modest optimiser is within 10 to
20% of gcc. Against that, a backend change costs about 8 to 12 lanes, a C or
LLVM toolchain, slower compiles on every `run`, and a much larger unverified
optimiser under a verified language.

**What the fast languages do that we don't.** They do their heavy
optimising on a functional intermediate form *before* reference counting
and code generation:
1. **Specialising higher-order code**: a loop given a lambda becomes a
   private copy with the lambda pasted in and its captured variables as
   plain parameters (Lean's `specialize`, GHC's specialiser, MLton and Roc
   by whole-program monomorphising and defunctionalising). Ours does this
   only for functions that capture nothing, at most 64 copies. The ticket
   for the rest (SW-2135) is parked as low impact; the survey says it is
   the largest general lever.
2. **Effects without a handler lookup at run time**: Koka's evidence
   passing runs a "tail-resumptive" operation as a direct call (10× on its
   counter benchmark); Eff, Effekt and Haskell's fused-effects compile known
   handlers away. Ours allocates a node and a closure per effectful step.
   Matt declined known-handler specialisation on 9 Nov (D3446), wanting
   general speed over parser-specific work.
3. **Small objects and inline allocation**: one-word values, 8-byte
   headers. Ours are three words. Our own measured model says this is worth
   only about 1.09× then 1.08× (SW-2441), so it stays on hold.

**Recommendation.**
- Keep Cranelift, the Rust runtime, and reference counting with reuse.
- Point the optimisation push at the shared middle (the erased IR and
  bytecode, which both the machine and native code run), not at the code
  generator.
- Start with about half a day of measurement (stage 0, §6) that would
  confirm or overturn this: fresh comparison numbers, instruction counts by
  bucket, a count of the function-value calls that specialisation would
  remove, and two cheap "ceiling" tests of what a better code generator
  could give.
- Then specialisation for capturing closures and dictionaries, then cheaper
  freeing and calls, and only then look again at effects and at a C or LLVM
  path for release builds.

Expected, all **[estimated]**: stage 1 gives 1.2 to 1.5× on the core
geomean (1.3 to 3× on closure-heavy programs); stage 2 another 1.1 to 1.3×.
That would bring the core ten from about 7.7× Lean to about 4 to 5×. Getting
under 3× needs the effects question (D4059) and probably one-word values.

## 1. What Stitchwort does today

All of this section is **[read]** in the code and notes of this branch
(`lane/SW-6650`, from `main` at `f3f9c13c9`), unless it says **[measured]**
and cites the report.

### 1.1 The pipeline

```
source ─► elaborator ─► kernel-checked terms            (crates/elab, crates/core; trusted: the kernel)
                              │
            ┌─────────────────┼──────────────────────────────┐
            ▼                 ▼                              ▼
   reference evaluator   erasure + lowering             JS generator
   (crates/core; slow,   (rt/erasure.rs, lower.rs)      (crates/js; from the checked
    the oracle)               │                          terms, not from the rt IR)
                              ▼
                     erased IR (rt/ir.rs)
                     opt · specialise · fusion · hoist · dead_params · trmc · sums · reuse
                              ▼
                     register bytecode (rt/code.rs): moves, drops, reuse tokens; borrow.rs
                        │                          │
                        ▼                          ▼
              the machine (rt/machine.rs)    Cranelift (crates/native/n1.rs)
              bytecode interpreter,          one function per bytecode body,
              frames on the heap             JIT for run/test, object file for build
                        └────── one Rust runtime (values, cells, numbers, text, effects) ──────┘
```

| Runner | What it is | Who uses it |
|---|---|---|
| Reference evaluator | The checker's own evaluator. Slow. The oracle of the differential tests | `run --reference`, `eval`, the REPL, and conversion while checking |
| The machine | A register-bytecode interpreter with its frames on the heap | `run --machine`, the playground (compiled to WebAssembly), the oracle for native code |
| Native code | The same bytecode, each body translated to one Cranelift function, calling the same Rust runtime | the default for `run`, `test` and `build` since SW-2546 (D3448) |
| JavaScript | An ES module generated from the checked terms | `run --js`, `extract` |

The native backend was designed on purpose as **"a native executor for
decisions the machine compiler already makes, not a new optimiser"**
(native-compilation.md §0). The bytecode fixes the registers, moves, drops and
reuse; native code carries them out without an interpreter's dispatch. That
sentence is the architecture, and most of what follows in this survey turns on
it.

### 1.2 The passes

| Pass | File | What it does | Nearest relative elsewhere |
|---|---|---|---|
| Erasure | `rt/erasure.rs` (shared with JS) | Types, proofs, erased parameters and fields are gone before the IR | Lean's erasure to `lcErased`; Idris 2's quantity 0; Rocq extraction |
| Simplifier | `rt/opt.rs` | Inlining small non-recursive functions, known constructors, case-of-case, direct calls of known functions, copies of a recursive function for a known function argument **that captures nothing** (at most 64 copies) | GHC's simplifier; Lean's LCNF `simp` and `specialize` |
| Empty-row variants | `rt/specialise.rs` | A row-polymorphic function called at the empty row gets a pure copy (`List.map` with no effects is a plain loop) | Koka's effect-polymorphism specialisation |
| Handler shapes | `rt/fusion.rs`, compiled handler dispatch | A state-passing handler runs as a loop; a handler's step is one closure that switches on the operation | Koka's tail-resumptive operations; Effekt's handler objects |
| Signature maps | `rt/hoist.rs` | Closed effect-signature maps are built once | let-floating |
| Dead parameters | `rt/dead_params.rs` | A parameter nothing reads is passed as nothing | GHC's absence analysis (part of demand analysis) |
| Loops from recursion | `rt/trmc.rs`, `rt/sums.rs` | `List.map` and `length`-style recursion run as loops (tail recursion modulo constructor, and modulo `+`) | OCaml's TRMC; Koka's TRMC (Leijen and Lorenzen 2023) |
| Reuse | `rt/code.rs`, `rt/reuse.rs` | A cell taken apart at its last use is rebuilt in place, also across calls (a copy of the callee takes the emptied cell as a token) | Lean's reset/reuse; Koka's Perceus reuse |
| Borrowing | `rt/borrow.rs` (stage B1) | A parameter a function only reads is lent, so read-only walks count nothing | Lean's borrow inference |
| `%run` twins | elaborator + lowering | A local definition's `let` is computed once per call when running (`sumTo.go%run` takes it as an argument), while proofs see the plain definition | worker/wrapper with a proof-side wrapper |

### 1.3 Values and memory

- **Reference counting, one thread, no cycles, no tracing collector.** Counts
  are plain (not atomic) increments, inline in native code.
- **In-place update comes from uniqueness at run time.** `Array.set`, record
  updates and constructor rebuilds mutate when the count is 1 and copy
  otherwise. `check` warns where an array change will copy (`W-ARRAY-COPY`),
  and the machine's profile counts copies. Nothing is refused: uniqueness is
  an optimisation the language reports on, not a type rule.
- **A value is three machine words (24 bytes)**: a kind byte and constructor
  tag, a payload, and a length used only by constructor cells and text
  (`value.rs`, test `a_value_is_three_words`). A constructor cell is a Rust
  `Rc<[Value]>`: 16 bytes of counts plus 24 bytes a field. So a list cell or
  tree node is 64 bytes where Lean's is 24, and a `Map` node 136 where
  Lean's is 48 (compact-values.md §0).
- **Numbers.** `Nat` is unary to the kernel and to proofs. At run time a
  `Nat` under 2^64, an `Int` in `i64` and every `Float` sit in the value with
  no allocation, with overflow checks falling back to big numbers
  (`num-bigint`). The kernel has its own literal form and a short pinned list
  of native operations (native-numbers.md).
- **Allocation.** mimalloc, with a per-run cache of freed cells in front of
  it that native code takes from and gives back to inline (`cell_cache.rs`).
- **Closures** are two allocations (an `Rc<Fun>` and a box of captures);
  unknown calls go through eval/apply with an inline cache per call site.

### 1.4 Effects

A computation is data: the library's `Comp` tree (`Done`, `Call`), plus a
`Bind` node the runtime adds. One loop runs a computation for a handler and
keeps pending continuations on a persistent linked list in the heap. So
capturing a continuation is keeping a pointer, and a resumption can be used
any number of times (multi-shot), re-entrantly. No stack switching, no CPS
of the whole program, nothing exotic asked of the code generator. The price
is allocation: a `Bind` node and a closure for each effectful step that
doesn't finish at once. Native code runs this runtime natively since the
native-only stages (NO1 to NO7): a built executable contains no interpreter.

### 1.5 Limits that are part of the semantics

Every call counts a step and checks a frame limit, in native code as on the
machine, so a runaway program stops with the same `E-RESOURCE` at the same
point on both (D1253). Native code keeps both counters in registers. The
differential tests go further: on the test programs, native code and the
machine make the same allocations and frees, event for event.

### 1.6 Trust

- A backend can only get a program's **output** wrong. It can't make a false
  proof check: checking uses the kernel's evaluator only, never compiled
  code. (Lean's `native_decide` and Rocq's `native_compute` are the opposite
  choice: see §2.8.)
- What the kernel itself trusts beyond its rules is a short table of pinned
  natives (number arithmetic and a few more), each bound by the hash of the
  definition it replaces (backend-trust.md §3).
- Native code is the one place where a compiler bug could read memory it
  doesn't own. backend-trust.md §2 lists what it trusts (five rows) and
  proposes a shape check before each field read.
- The evidence for the backends is differential: every runner against the
  reference evaluator, and native code against the machine down to the
  allocation trace.

### 1.7 "Lazy natives" is not run-time laziness

Stitchwort is strict. lazy-natives.md is about the *checker*: a native
operation inside a type (`f x < g y`) shouldn't compute its arguments unless
something takes the result apart. It doesn't bear on the compile strategy.

## 2. How comparable languages compile

The October note covered Lean, Koka, Idris 2, Agda, Rocq, Roc, Unison,
Effekt and OCaml 5 with sources. This section adds what that note didn't
have (GHC, MLton, flambda, the verified compilers, WebAssembly, Swift), the
numbers, and what has changed since.

### 2.1 At a glance

| Language | Optimising middle | Memory | Effects | Code generator | Target of trust |
|---|---|---|---|---|---|
| **Stitchwort** | erased IR: inlining, known constructors, empty-row copies, TRMC; thin | RC, reuse, borrowing (B1); 3-word values | heap continuations, a run loop; multi-shot | Cranelift, JIT and object files; bytecode interpreter; JS | kernel; backends tested differentially |
| Lean 4 | LCNF: simplifier, **specialisation**, then λRC with borrow inference and reset/reuse | RC; 1-word values, small numbers in the pointer | none (monads, specialised) | C through clang (an LLVM emitter exists in the tree) | kernel; compiler trusted only by `native_decide` |
| Koka | Core: inlining, specialisation, then Perceus RC | precise RC, drop specialisation, reuse, FBIP | **evidence passing**; tail-resumptive operations in place | C11, mimalloc | none claimed |
| Roc (the Zig rewrite) | monomorphise, lambda sets (defunctionalise), then explicit RC insertion | RC | none | LLVM bitcode for release; its own "dev" backends and an interpreter for development | none claimed |
| OCaml | closure conversion and inlining; flambda (opt-in) adds specialisation and unboxing | generational tracing GC; 1-word values, tagged ints | fibers (one-shot), runtime stack switching | its own simple native generator | none claimed |
| GHC | Core: the simplifier, specialiser, demand analysis and worker/wrapper; STG; Cmm | generational tracing GC; lazy | none built in (libraries, specialised away) | its own native generator by default; LLVM optional | none claimed |
| MLton | **whole program**: monomorphise, defunctionalise, SSA optimiser, unboxing and flattening | tracing GC | none | native, C or LLVM | none claimed |
| Idris 2 | erasure by quantity 0, little else | Chez's GC (RefC: RC, experimental and slower) | none | Chez Scheme by default | none claimed |
| Agda | erasure of proofs and some arguments | GHC's | none | Haskell through GHC; JS | none claimed |
| Rocq extraction | erasure | OCaml's | none | OCaml, Haskell or Scheme source | extraction and OCaml trusted; CertiRocq is a (mostly) verified alternative to Clight |
| F\* / Low\* | a first-order subset only | manual | none | C through KaRaMeL | paper proof for the translation; the tool itself unverified |
| CakeML | 12 verified intermediate languages | verified generational GC | none | verified, six architectures | **the whole compiler is proved** |

### 2.2 Lean 4

- **Pipeline [cited].** The paper "Counting Immutable Beans" (Ullrich and de
  Moura) defines λRC, with borrowed parameters that don't touch the count,
  inferred by a heuristic, and reset/reuse for in-place rebuilds. The
  compiler emitted only C then, with the runtime in C
  ([paper](https://arxiv.org/pdf/1908.05647)). A new code generator written
  in Lean (LCNF) was switched on in June 2025, with little speed-up expected
  from the switch alone
  ([Zulip archive](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/New.20compiler.20has.20been.20enabled.html));
  release v4.30.0 ported C emission to it and reports about 15% smaller
  binaries and "slight speedups"
  ([release notes](https://lean-lang.org/doc/reference/latest/releases/v4.30.0/)).
  `EmitLLVM.lean` is still in the tree
  ([source](https://github.com/leanprover/lean4/tree/master/src/Lean/Compiler/IR));
  its status is **[unverified]**.
- **What each optimisation is worth, by the paper's own ablations [cited].**
  Turning off reset/reuse: 3.23× slower on rbmap, 1.64× on const_fold.
  Turning off borrow inference: 1.14× and 1.16× on two programs, about 1.0×
  elsewhere. Forcing atomic counts everywhere: 1.13× to 2.31× slower.
  We have the first, stage B1 of the second, and never pay the third (one
  thread).
- **Against others [cited, the authors' benchmarks].** With Lean = 1.00:
  OCaml 1.03 to 5.11, GHC 2.44 to 3.3, MLton 0.54 to 1.15, Swift 0.64 to
  8.08. So this design is level with or ahead of the mature tracing-GC
  compilers on allocation-heavy functional code, and behind MLton where
  unboxed arrays matter.
- **Representation [cited].** `Nat` and `Int` are tagged pointers: a small
  number inside the word, otherwise a pointer to a GMP number. Types,
  universes and proofs are erased
  ([reference](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Foreign-Function-Interface/)).
  Our reading of today's generated C found an 8-byte header and a 24-byte
  list cell ([lean-runtime-speed.md](../research/lean-runtime-speed.md) §1.2,
  **[read]**); the 2019 paper gave larger figures.
- **The lever we lack [read, SW-2318].** In the C that Lean wrote for our
  benchmark ports, the loops are specialised copies with the lambda's
  captures as parameters, no closure and no indirect call
  (`Specialize.lean`). lean-runtime-speed.md ranks this first among Lean's
  advantages on our programs.

### 2.3 Koka

- **Perceus [cited].** Precise reference counting with reuse; on a
  red-black tree benchmark (42 M insertions) within 10% of C++ `std::map`;
  with the count optimisations off, more than 2× slower
  ([PLDI 2021](https://www.microsoft.com/en-us/research/wp-content/uploads/2021/06/perceus-pldi21.pdf)).
  The follow-up measures the purely functional tree about 19% *faster* than
  `std::map`, with OCaml 1.7× and GHC 3× slower than Koka, and says Lean's
  reuse can cause "an arbitrary increase in peak memory"
  ([ICFP 2022](https://www.microsoft.com/en-us/research/uploads/prod/2023/07/flreuse.pdf)).
  The papers also say where it loses: a tracing collector probably does
  better with much short-lived allocation and no reuse, and OCaml and
  Haskell match or beat Koka on programs with heavy sharing.
- **Effects [cited].** Evidence passing: the handler for each effect is
  passed down as a hidden argument, so finding it is a constant offset. A
  *tail-resumptive* operation (one whose handler finishes by resuming, as
  `get` and `put` do) runs as a plain call with no continuation captured.
  Switching that off makes the counter benchmark **10× slower**;
  bind-inlining is worth 25%. Where a real continuation is needed, Koka is
  about 5× slower than OCaml's fibers (`mstate`), and about 5× faster where
  it must be resumed more than once (`nqueens`)
  ([ICFP 2021](https://www.microsoft.com/en-us/research/uploads/prod/2021/08/genev-icfp21.pdf)).
- **Target.** C11, "no runtime system needed", mimalloc
  ([Perceus report](https://www.microsoft.com/en-us/research/uploads/prod/2020/11/perceus-tr-v1.pdf)).

### 2.4 Roc

- The team is rewriting its 300,000-line Rust compiler in Zig. The plan:
  emit LLVM bitcode directly instead of using LLVM's API, keep fast
  development backends, and add an interpreter for a faster edit-run loop
  ([Feldman's plan](https://gist.github.com/rtfeldman/77fb430ee57b42f5f2ca973a3992532f)).
  The rewrite's tree has `dev`, `llvm` and `wasm` backends
  ([source listing](https://api.github.com/repos/roc-lang/roc/contents/src/backend)).
- Its pipeline is the clearest statement of the "optimise before counting"
  design: checked modules, a monomorphic IR, lambda sets solved so that "by
  codegen time, a closure is a tagged union", then reference counts inserted
  as explicit statements, and backends that only carry them out
  ([design.md](https://raw.githubusercontent.com/roc-lang/roc/main/design.md),
  [lambda sets](https://raw.githubusercontent.com/roc-lang/roc/main/design/lambda-set-specialization.md)).
  Morphic, its alias analysis for in-place mutation, was dropped as
  unmaintained.
- Roc is the one comparable language with a development/release split: a
  fast simple generator while you work, LLVM for the shipped binary. No
  benchmark numbers were found **[unverified]**.

### 2.5 OCaml and GHC: simple code generators behind strong middles

- **OCaml [cited].** Every value is one word: a tagged integer or a
  pointer to a block with a one-word header
  ([Real World OCaml](https://dev.realworldocaml.org/runtime-memory-layout.html)).
  `ocamlopt`'s native generator is simple; flambda (opt-in since 4.03) adds
  inlining, specialisation and unboxing at a compile-time cost
  ([manual](https://ocaml.org/manual/flambda.html)). OCaml is the usual
  example of a plain code generator giving good speed because the
  representation is compact and allocation is cheap.
- **OCaml 5 effects [cited].** Fibers: a small growable stack per handler,
  one-shot continuations. Code that doesn't use effects pays about 1% on
  average; binaries grow 19% for the stack checks
  ([PLDI 2021](https://arxiv.org/pdf/2104.00250)).
- **GHC [cited].** The default is GHC's own native code generator; LLVM is
  opt-in, "generally" as fast, sometimes much faster on numeric code, with "a
  significant increase in compilation times"
  ([user guide](https://downloads.haskell.org/ghc/latest/docs/users_guide/codegens.html)).
  The paper that introduced the LLVM backend found "little difference"
  across the NoFib suite, the native generator slightly ahead, LLVM up to
  2.8× faster on array loops, and compile time 65% lower with the native
  generator. Its native generator's own optimisation was branch-chain
  elimination and constant folding, against about 60 LLVM passes
  ([Terei and Chakravarty 2010](https://www-new.llvm.org/pubs/2010-09-HASKELLSYM-LLVM-GHC.pdf);
  old hardware, but the only head-to-head found). GHC's speed comes from
  Core: the simplifier, the specialiser, strictness analysis and
  worker/wrapper unboxing
  ([optimisation flags](https://downloads.haskell.org/ghc/latest/docs/users_guide/using-optimisation.html)).

### 2.6 MLton: the whole-program end of the range

MLton monomorphises every polymorphic function, removes closures by
defunctionalisation, and optimises a first-order typed SSA form, so
higher-order functions, modules and polymorphism cost nothing at run time
([whole-program optimisation](https://raw.githubusercontent.com/MLton/mlton/master/doc/guide/src/WholeProgramOptimization.adoc),
[closure conversion](https://raw.githubusercontent.com/MLton/mlton/master/doc/guide/src/ClosureConvert.adoc)).
On its own table, SML/NJ and Poly/ML take 1.2× and 3× MLton's time on
barnes-hut and 33× to 47× on md5, though Poly/ML beats it on one program;
MLton's compile takes about ten times as long (2.70 s against 0.20 s on
barnes-hut)
([performance](https://raw.githubusercontent.com/MLton/mlton/master/doc/guide/src/Performance.adoc)).
In the Lean paper's table (§2.2) MLton is ahead of Lean on qsort and deriv.
It needs the types, which we erase before the IR.

### 2.7 Idris 2, Agda, Rocq, F\*: borrowing a backend

- **Idris 2 [cited].** Chez Scheme by default; Racket, Gambit, JS and an
  experimental reference-counted C backend that is "slower than the
  Scheme-based generators"
  ([backends](https://idris2.readthedocs.io/en/latest/backends/index.html),
  [RefC](https://idris2.readthedocs.io/en/latest/backends/refc.html)). The
  FAQ's one number: Idris 2 checks its own source in 93 s on Chez against
  125 s when built through Idris 1, and says the Scheme route isn't meant
  as the long-term answer
  ([FAQ](https://idris2.readthedocs.io/en/latest/faq/faq.html)).
- **Agda [cited].** Haskell through GHC, or JS; erasure covers proofs and
  clearly erasable arguments, and misses calls through lambda-bound
  variables
  ([compilers](https://agda.readthedocs.io/en/latest/tools/compilers.html)).
- **Rocq [cited].** Extraction to OCaml, Haskell or Scheme. The extractor
  and the OCaml compiler are trusted
  ([refman](https://rocq-prover.org/doc/V9.0.0/refman/addendum/extraction.html),
  [Monniaux and Boulmé](https://arxiv.org/abs/2201.10280)). MetaRocq has a
  verified erasure; CertiRocq compiles from it to Clight or WebAssembly with
  large parts verified, and CompCert below
  ([MetaRocq](https://github.com/MetaRocq/metarocq),
  [CertiRocq](https://github.com/CertiCoq/certicoq)).
- **F\* / Low\* [cited].** Only a first-order, C-like subset is extracted to
  C (KaRaMeL), with a paper proof of the translation
  ([KaRaMeL](https://github.com/FStarLang/karamel)). Not a route for a
  functional language with closures and effects.

### 2.8 Trust: what a backend adds to what must be believed

- **Nobody comparable has a verified backend.** Lean's maintainers say
  foundational trust in executables is "not in lean's future"
  ([Zulip archive](https://leanprover-community.github.io/archive/stream/113488-general/topic/Trusting.20native_decide.html)).
  Lean's `native_decide` lets compiled code decide a proposition; it "trusts
  the Lean compiler" and every `@[implemented_by]` and `@[extern]`, and
  shows up as an axiom
  ([source](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Tactics.lean)).
  Stitchwort has no such door: checking never runs compiled code (§1.6).
- **Verified compilers exist and are slower, not hopeless.** CompCert's
  code is about 10% slower than `gcc -O1`, 15% than `-O2`, 20% than `-O3`
  ([compcert.org](https://compcert.org/compcert-C.html)). CakeML proves its
  whole backend, garbage collector included, and is "relatively close" to
  other ML compilers on small pure programs, behind on imperative ones
  ([JFP paper](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/E43ED3EA740D2DF970067F4E2BB9EF7D/S0956796818000229a.pdf/the-verified-cakeml-compiler-backend.pdf)).
  Both are many person-years.
- **Cranelift is the smallest of the industrial options.** Its site claims
  about 200,000 lines against LLVM's 20 million
  ([cranelift.dev](https://cranelift.dev/)), and its instruction-selection
  rules have been checked with an SMT solver for integer operations on
  aarch64, which reproduced three known bugs and found two new ones
  ([Crocus, ASPLOS 2024](https://cs.wellesley.edu/~avh/veri-isle-preprint.pdf)).
  Emitting C adds a C compiler's optimiser and C's undefined behaviour:
  every overflow, shift and pointer use we emit would have to be defined C.

### 2.9 Code generators: Cranelift, LLVM, C, and the small ones

| Target | Code quality | Compile speed | Who uses it for a functional language |
|---|---|---|---|
| LLVM | the reference | slowest | Roc (release), Effekt, GHC (opt-in), MLton (one of three) |
| C through clang or gcc | the same as LLVM, plus inlining of a C runtime's header functions | slowest plus process start-up and parsing | Lean 4, Koka, Idris 2 RefC |
| Cranelift | claimed "~14% slower than an LLVM-based system", and compiling "about an order of magnitude faster" ([cranelift.dev](https://cranelift.dev/)); the paper it cites doesn't contain that 14% **[unverified]**; LWN reports "twice as slow on some benchmarks" ([LWN 2024](https://lwn.net/Articles/964735)) | fast | Wasmtime; Rust debug builds; us. No mature functional language as its main backend |
| A project's own simple generator | good enough when the middle is strong (OCaml, GHC) | fast | OCaml, GHC, Roc's dev backends |
| Copy-and-patch templates | about LLVM `-O0` level; within a few percent of Cranelift on WebAssembly kernels ([Xu and Kjolstad](https://arxiv.org/abs/2011.13127)) | fastest | CPython 3.13's JIT, "about as fast as the existing specializing interpreter" ([PEP 744](https://peps.python.org/pep-0744/)) |
| QBE | aims at "70% of the performance ... in 10% of the code" ([QBE](https://c9x.me/compile/)) | fast | hobby languages |

What Cranelift lacks, from its own authors **[cited]**: its mid-end does
value numbering, loop-invariant code motion, rematerialisation and rewrite
rules, worth about 2% over a classical pipeline; the only loop optimisation
is hoisting, and control-flow rewrites are future work
([Fallin, 2026](https://www.cfallin.org/blog/2026/04/09/aegraph)). An
inliner arrived in 2025, driven by the embedder, off by default
([Fitzgerald](https://fitzgen.com/2025/11/19/inliner.html)). It can inline
only functions given to it as Cranelift IR, so it can't inline our Rust
runtime helpers. None of this hurts pointer-chasing functional code much; it
would hurt tight numeric loops.

### 2.10 WebAssembly, for the playground

- **What has changed since October's "not ready" [cited].** Tail calls are
  in every engine: Firefox 121
  ([MDN](https://developer.mozilla.org/en-US/docs/Mozilla/Firefox/Releases/121)),
  Safari 18.2
  ([WebKit](https://webkit.org/blog/16301/webkit-features-in-safari-18-2/)),
  and Chrome (its version **[unverified]**); the proposal is at phase 5
  ([features.json](https://raw.githubusercontent.com/WebAssembly/website/main/features.json)).
  Stack switching is still phase 3 and not in stable browsers, but we don't
  need it: our continuations are heap data.
- **WasmGC** (Chrome 119, Safari 18.2;
  [V8](https://v8.dev/blog/wasm-gc-porting)) is how OCaml, Kotlin, Dart and
  Scheme now reach the browser; Jane Street reports wasm_of_ocaml 2× to 8×
  faster than js_of_ocaml
  ([OCaml backstage, 2026](https://ocaml.org/backstage/2026-04-16-wasm-of-ocaml-what-changed-since-6-1)).
  It doesn't suit us: the engine's collector owns the objects, so there is
  no reference count to test for uniqueness and no reuse in place. A
  Stitchwort wasm backend would use linear memory with our runtime, as the
  playground's machine already does.
- **What still blocks it [read].** Deep recursion. Native code reserves a
  stack sized for the frame limit; a browser's wasm stack is small and
  fixed, and the machine avoids the issue by keeping frames on the heap.

## 3. The comparison, axis by axis

### 3.1 Run-time speed, and where ours goes

**The standing [measured, Overmind, 10 Nov, `292a85385`;
[SW-2295](../reviews/SW-2295-comparative-speed.md)].** Geometric means of
time, native over the other runner (above 1 we are slower):

| Set | native / CPython | native / Lean |
|---|---:|---:|
| Core (10 programs, 8 of them AoC days) | 1.82× | 7.67× |
| Wide (5: Lean's own benchmarks, spectral-norm, mapops) | 0.31× | 2.60× |
| All 15 | 1.01× | 5.35× |

Three days of work in November moved the core set from 5.46× to 1.82×
CPython: in the runtime, the library, the shared middle, and what native
code does inline instead of calling the runtime for. None of it was a
better code generator.

**Where a native run's time goes [measured, samply, 7-8 Nov;
[SW-2296](../reviews/SW-2296-native-profiles.md),
[SW-2417](../reviews/SW-2417-native-effect-share.md)].** Some of this has
improved since (cells are now made inline through a cell cache, handlers
dispatch through one closure), so the shares need re-measuring (stage 0):

| Kind of program | Generated code | The allocator | Rust runtime (apply, effects, walks that free, entry points) |
|---|---:|---:|---:|
| Data structures (octopus, matcher, dijkstra, binary-trees) | 41 to 50% | 20 to 36% | 8 to 33% |
| Effect-heavy (disk, bridge, expressions, scan) | 21 to 25% | 31 to 35% | 37 to 46% |
| Big numbers (pidigits) | under 1% | 2% | 76% (the big-number library) |

On the two parsers the split by purpose is starker: the parsers' own
compiled code is 13% of the time; allocation, freeing and cloning 52%;
applying function values 17 to 19%; the effect loop 12%.

**The gap to Lean is instructions, not memory [measured, compact-values.md
§1.4].** Native code ran 11.3 times Lean's instructions for 11.7 times its
time. So smaller objects alone can't close it; doing less work can.

**What a better code generator could give [estimated].** Take the
generated-code share *g* and a speed-up *s* of that code; the whole run
speeds up by 1 / (1 − g + g/s).

| | *s* = 1.15 (Cranelift's own claim) | *s* = 1.3 | *s* = 2 (LWN's worst cases) |
|---|---:|---:|---:|
| *g* = 22% (effect-heavy) | 1.03× | 1.05× | 1.12× |
| *g* = 45% (data structures) | 1.06× | 1.12× | 1.29× |

A C or LLVM route could also inline the runtime's small helpers into the
generated code, which Cranelift can't. The helpers' entry points are 5 to
20% of time [measured]; if inlining halved that, another 1.03 to 1.11×
[estimated]. So: **about 1.05 to 1.4×, most likely 1.1 to 1.2×, against a
gap of 5 to 8×.**

### 3.2 Compile time

- **Ours [measured, SW-2557, SW-5130].** A 196-body AoC day compiles in
  0.33 to 0.37 s and the 259-body roguelike in 0.45 to 0.48 s, in process,
  and nothing at all on a second run of an unchanged program (the code
  cache). That is what makes native code usable as the default for `run`
  and `test`.
- **Others [cited].** Cranelift claims an order of magnitude over LLVM. GHC's
  native generator compiled NoFib in 65% less time than its LLVM backend.
  MLton's whole-program optimiser takes about ten times its rivals' compile
  time. Roc keeps a separate fast backend, and is adding an interpreter,
  exactly because LLVM is too slow for the edit-run loop.
- **A C route for us [estimated].** A C compiler adds a process, a parse and
  an optimiser per run: seconds, not tenths, for an AoC day. Lean and Koka
  accept that because they are build-then-run tools. Stage 0 can put a
  number on it by timing clang on the C that Lean writes for our benchmark
  ports.

### 3.3 Memory management

- **Reference counting with reuse is right for this language.** Arrays and
  records that update in place when unique, costs that match the proved time
  bounds (no collector pauses to explain away), no cycles to collect, one
  thread so no atomic counts (which cost Lean 1.13 to 2.31× and Swift about
  25% when forced **[cited]**:
  [Lean paper](https://arxiv.org/pdf/1908.05647),
  [Choi et al.](https://docs.rs/crate/biasedrc/latest/source/paper.pdf)).
  The Lean and Koka papers show the design level with OCaml and ahead of
  GHC on allocation-heavy functional code.
- **We have most of the published optimisations**: moves at last use,
  early drops, reuse (also across calls), TRMC, borrowing stage B1.
- **What we lack from that literature:** *drop specialisation* (Perceus:
  when a cell is taken apart, free it inline and count its children there,
  instead of a generic recursive free; freeing structures through Rust's
  drop code was 15 to 26% of every AoC program [measured, SW-2296]); the
  rest of borrow inference (B2, B3, closures and the effect loop); a small
  header (we carry an unused weak count); one-word values.
- **Our own measurement tempers the last one.** The compact-values model
  and experiment put two-word values at 1.09× and one-word values at a
  further 1.08× (SW-2441), each just under the gate Matt set (D3435).

### 3.4 Effects and handlers

| Strategy | Who | Cost of an operation that just resumes | Multi-shot | Asks of the code generator |
|---|---|---|---|---|
| Heap continuations and a run loop | **Stitchwort** | a node, a closure, a trip through the loop: thousands of instructions [measured: about 5,700 on the `Tick` floor before dispatch] | yes, re-entrant | nothing |
| Evidence passing, tail-resumptive in place | Koka | a direct call through the evidence; 10× better than without [cited] | yes | a yield check after effectful calls |
| Fibers | OCaml 5 | a continuation object and two stack switches | no | stack switching, stack checks |
| Compile known handlers away | Eff, Effekt (partly), fused-effects under GHC | none: the clause is inlined at the operation | yes | nothing; needs the specialiser |

Our design is the most general and asks least of a backend (it is why
native code and a future wasm backend need no stack tricks), and it is the
slowest per operation. The fast systems are fast because the common
operation never reaches a handler at run time. For us that means one of:
(a) operations run in place where the handler is tail-resumptive (stage C
of operations in place measured 3 to 26× fewer effect-loop steps but only
1.04 to 1.11× in machine time, and Matt stopped it, D3430), or (b) known
handlers compiled away by the specialiser, which Matt declined as
parser-specific (D3446). The survey's evidence is that (b) is not
parser-specific in the languages that do it: it is what their general
specialiser does to any handler in view. That is D4059.

### 3.5 Dependent types and erasure

Everyone erases types and proofs before code generation; the differences
are in how much is known to be erasable. Ours is driven by the kernel's own
proof marks and shared between backends (`rt/erasure.rs`), with dead
parameters removed after it; Agda's misses arguments passed through
lambda-bound variables; Idris 2's is by quantity. Nothing here argues for a
change. One thing erasure costs us: the IR has no types, so type-directed
unboxing (Lean's `UInt64` and `Float` fields, MLton's flattening) and
monomorphising are unavailable without carrying types further.

### 3.6 The trusted base

| Route | What it adds to what must be believed for a program's output |
|---|---|
| Today (Cranelift, Rust runtime) | lowering, the passes, the bytecode compiler, `n1.rs`, Cranelift (about 200,000 lines, partly SMT-checked rules), the runtime. Checked by differential tests down to allocation traces |
| C through clang | the same middle, a C emitter, a C twin or C interface of the runtime, clang and LLVM (20 million lines), and freedom from C's undefined behaviour in everything emitted |
| LLVM directly | as C without the C semantics; LLVM's own undefined-value rules instead |
| Another language's backend (Chez, OCaml) | their compiler and collector; and our resource limits and reuse would have to be rebuilt or dropped |
| A verified route (CompCert below C, or CakeML-style) | far less; costs 10 to 20% speed (CompCert) and a research programme |

For proofs, none of these matter: no backend can make a false theorem
check. For a *proved tool* (the formatter) they matter in the ordinary way:
the theorem is about the program's meaning, and the binary is believed to
the extent the backend is. Today's route is the smallest of the practical
ones.

### 3.7 Portability

Cranelift covers macOS and Linux on arm64 and x86-64, which is everything
we ship [read, native-only.md §4]. The playground runs the machine compiled
to WebAssembly. A C route would be the most portable in principle, and
needs a C compiler on the user's machine. A wasm backend is the only route
that speeds the playground up (§2.10).

### 3.8 Engineering cost for a small team of agents

- The Rust runtime is shared by the machine, native code and the playground,
  and the differential tests compare them event for event. Every route that
  keeps this (staying on Cranelift; LLVM) is cheap to keep correct. Every
  route that needs a second runtime (C, Chez, WasmGC) doubles the surface.
- Cranelift's cost is that each fast path (a reference count, a cell from
  the cache, the apply stubs) is written by hand as Cranelift IR, where
  Lean's C runtime gets them inlined from a header for free.
- Each comparable project that owns its backend has rewritten it at least
  once (Lean's new code generator, Roc's Zig rewrite, Effekt's backends).
  A thin backend over a shared bytecode is the cheapest thing to rewrite.

## 4. Is the architecture right? The alternatives, with gain and cost

**Yes, for the part usually meant by "architecture"**: our own runtime with
reference counting and reuse, compiled straight to machine code in
process. It is the Lean and Koka family, which is the fastest family among
comparable languages; it needs no outside tool; it compiles in tenths of a
second; and it adds the least to the trusted base. Choosing Cranelift over C
cost perhaps 10 to 20% of run time [estimated, §3.1] and bought the
in-process compile, the shared runtime and the small trusted base.

**The part that is unusual, and limits speed**, is that the native compiler
is by design "a native executor for decisions the machine compiler already
makes". Every comparable fast compiler has a strong optimising middle; ours
is thin, and the native compiler adds nothing to it. That was the right way
to get native code working and agreeing with the machine. It is now the
ceiling.

Gains are over today's native code on the core programs, **[estimated]**
unless marked. Lanes are the October note's unit (one stage, one lane).

| # | Alternative | Expected gain | Why that number | Cost and risks |
|---|---|---|---|---|
| 1 | **Specialise on capturing closures, partial applications and dictionaries** in `opt.rs` (Lean's `specialize`) | 1.2 to 1.5× core geomean; 1.3 to 3× on closure-heavy programs | lean-runtime-speed.md's reading of Lean's C for matcher and octopus; generic applies were 17 to 22% of the parsers' time and each closure is two allocations [measured] | 3 to 5 lanes; code growth needs a budget; both runners get it; steps and frames fall, never rise |
| 2 | **Cheaper frees and calls**: drop specialisation, our own cell header, the cheaper call protocol (SW-2322) | 1.1 to 1.3× | frees 15 to 26% [measured]; call protocol 5 to 20% by reading | 3 to 4 lanes; allocation traces change in both runners together |
| 3 | **Effects: handlers in view compiled away, or tail-resumptive operations in place** | 2 to 4× on effect-heavy programs; little elsewhere | parsers' own code is 13% of their time [measured], so the ceiling is about 7×; Koka's 10× on its counter benchmark [cited] | 4 to 8 lanes; D3430 and D3446 stand against it; our stage C got 1.04 to 1.11× where 2 to 3× was predicted |
| 4 | **One-word values** with typed unboxed fields | 1.09× then 1.08× [measured model, SW-2441] | compact-values.md V4 | 35 to 55 lane-hours by that note; touches everything |
| 5 | **Emit C** for `build` (Lean, Koka) | 1.05 to 1.4×, most likely 1.1 to 1.2× | §3.1 | 8 to 12 lanes; a C compiler for users; a C side to the runtime; seconds of compile; the largest addition to the trusted base |
| 6 | **LLVM** for `build` (Roc) | as 5, the upper half more reachable (the Rust runtime's helpers can be inlined as bitcode) | §3.1 | 10 or more lanes; a heavy dependency to keep up with, the reason Roc gives for emitting bitcode itself |
| 7 | **Typed whole-program middle** (MLton, Roc: monomorphise, defunctionalise) | 1.5 to 3× on higher-order code, mostly the same wins as 1 | MLton's and Lean's tables [cited] | large: types carried through erasure, a new IR; overlaps 1 |
| 8 | **A better interpreter or a template JIT** | nothing for the CLI (native code is already past it); 1.3 to 2× for the playground | interpreter-speed.md; CPython's JIT is level with its interpreter [cited] | 2 to 3 lanes; playground only |
| 9 | **A wasm backend for the playground**, from the same bytecode | 2 to 4× over the machine in the browser | by analogy with native over the machine (2.6 to 10× [measured] natively) | 10 or more lanes; deep recursion in a browser's fixed stack is unsolved |
| 10 | **Another language's backend** (Chez, OCaml, GHC) | unknown; loses reuse, exact limits and the trace agreement | Idris 2's RefC is slower than its Chez; Unison's Chez route gave 470× over its interpreter on one loop [cited] | rewrites the runtime; not recommended |

Rows 1 to 4 are changes to the shared middle and runtime. They multiply
with each other and with any later backend change, and they help the
machine and the playground too. Rows 5 and 6 pay only on the generated-code
share, which rows 1 to 3 would *grow* (less runtime, more of the time in
the program's own code). That is the argument for the order: a backend
change is worth more after the middle is fixed than before.

## 5. The biggest wins before any backend change

In order of expected payoff, with the evidence:

1. **Specialisation for function arguments that capture variables.**
   Today `known_function` in `opt.rs` copies a recursive function only for
   an argument that captures nothing, and at most 64 copies in a program.
   So `xs.map (x => x + offset)`, `table.get` passed to a fold, and every
   `Ord` dictionary built from a local stay generic: a closure (two
   allocations), then a trip through the apply path per element. Lean,
   GHC, MLton and Roc all remove exactly this. SW-2135 is the ticket, parked
   and labelled low impact; that label was set from the interpreter's
   viewpoint and the survey disagrees with it.
2. **Freeing.** A unique cell taken apart is already reused or cached
   inline. A *dropped* structure is freed by a generic walk through Rust's
   drop code. Perceus's drop specialisation, and frees compiled per
   constructor shape, attack the 15 to 26%.
3. **The call protocol** (SW-2322): keep exact step and frame counts
   (D1253 stands) but stop checking an error flag in memory after every
   call.
4. **Closures as one allocation, and the rest of borrowing** (SW-2577,
   SW-2521, SW-2528): fewer counts on captures and on the effect loop's
   step function.
5. **Effects** (D4059), if Matt reopens it.
6. **Library data structures**: part of the gap to Lean on the AoC programs
   is that Lean's ports use a hash map and flat arrays where ours use a tree
   map and lists. That is a library question, not a compiler one, and
   `Array` (D2508) and the array-backed solver (SW-6621, day 9 nine times
   faster) are already moving it.

Not on the list: Cranelift settings, instruction selection, register
allocation. Nothing in the profiles points at them.

## 6. Recommended direction, staged

**Stage 0: measure (about half a day of lane time and one Overmind run of
about 35 minutes [estimated from the 10 Nov run's 2,018 s]).** Nothing is
built for users. Each item can overturn part of this note.

| Measurement | What it decides |
|---|---|
| `task bench:compare` with native, CPython and Lean on today's `main`, and `task bench:instructions` | The baseline. A month of library and runtime changes has landed since the last run |
| `task profile:native` on the core ten, shares by bucket: generated code, allocating, freeing, apply and closures, effect runtime | Whether the generated-code share is still 22 to 50%. **If it is over about 65% on most programs, the backend case is stronger than this note says** |
| From the `call-counts` build: per program, how many applies of function values come from call sites that capturing-closure specialisation would make direct | Stage 1's go or no-go: go if it would remove at least half the applies on at least half the programs |
| Ceiling test A: `set_nat` today against October's hand translation (0.68 s with our layout, 0.12 s with unboxed numbers; native-compilation.md §3, Appendix A) | How far generated code still is from "what a perfect compiler would emit for this layout" |
| Ceiling test B: the C that Lean writes for our ports, compiled at `-O0`, `-O1` and `-O3`, timed for both compile and run | How much a top optimiser matters for *this style* of code, and what a C route would cost in compile time. If `-O1` is within 1.2× of `-O3`, code-generator quality is not the lever |

**Stage 1: specialisation in the shared middle (3 to 5 lanes, Opus;
SW-2135 widened).** Capturing closures and partial applications as extra
parameters, instance dictionaries built from locals, the library's loop
helpers, a size budget instead of the cap of 64. Go on if the core geomean
improves by 15% or more in instructions.

**Stage 2: frees, the call protocol, closures (3 to 4 lanes).** Each
measured alone, kept at 3% or more on the core set.

**Stage 3: look again**, with stage 0's measurements repeated:
- at effects, if D4059 says so;
- at one-word values, by rerunning the compact-values model (its gate was
  missed narrowly, and less runtime overhead raises its share);
- at a C or LLVM path for `build` only, if generated code is by then most
  of the time. `run` and `test` stay on Cranelift either way.

**What to keep fixed throughout.** The shared runtime; native code agreeing
with the machine in results, limits and allocation trace on the test
programs (so optimisations go in the shared IR and bytecode, where both
runners get them); checking never running compiled code; and Matt's rule
from November: profile first, change only a measured hotspot, judge on the
wide set and `bench:aoc`, never edit a benchmark's source.

## 7. Decisions for Matt

**D4057. Stay on Cranelift with our own runtime, and do no C or LLVM
backend work until the middle has been optimised and re-measured?**
[rec: yes]
- The problem: a backend change is the most visible "native compiler
  optimisation", and the survey says it would buy about 1.1 to 1.2× for 8
  to 12 lanes, a toolchain dependency and a bigger trusted base.
- The change: none to the architecture. D1251's "C kept in mind for a later
  standalone build" stays as stage 3's question.
- What it should do: keep compiles at tenths of a second and the trusted
  base as it is, while the larger wins are taken first.

**D4058. Point the optimisation push at the shared middle, starting with
stage 0's measurements and then specialisation (stage 1)?** [rec: yes]
- The problem: native code is 5 to 8× slower than Lean [measured], and
  half to three quarters of a run is outside the generated code [measured
  in November].
- The change: stage 0 (measure), then SW-2135 widened to Lean's scope,
  then stage 2. This reverses SW-2135's "low impact, parked" standing.
- What it should do: about 1.2 to 1.5× on the core geomean from stage 1 and
  1.1 to 1.3× from stage 2 [estimated], on the machine and the playground
  as well as native code.

**D4059. Effects: keep the 9 November position (no known-handler
specialisation, an explained gap is acceptable) until stage 1 is built and
measured, then decide with its numbers?** [rec: yes, keep it closed for now]
- The problem: effect-heavy programs are where we are furthest behind (the
  parsers were 16× and 45× CPython before the last handler work), and every
  fast effects implementation surveyed gets its speed by not reaching a
  handler at run time.
- The change: none now. Stage 1's specialiser is the machinery that would
  do it, as a general pass and not a parser special case, so the question
  is better asked once that exists: "let the specialiser also inline a
  handler it can see?"
- What it should do if later reopened: 2 to 4× on effect-heavy programs
  [estimated; our last estimate of this kind was three times too high].

**D4060. A target and a stop rule for the push: core ten at 4.5× Lean or
better (from 7.67×) and still ahead of CPython overall, stopping when two
stages in a row give under 5%?** [rec: yes, numbers to be confirmed after
stage 0]
- The problem: November's push ended at diminishing returns without a line
  to stop at.
- The change: a stated goal that stages 1 and 2 are expected to reach, and
  that needs D4059 or one-word values to beat.
- What it should do: say in advance when the push is done.

## 8. What could not be verified

- **Cranelift's "~14% slower than LLVM".** cranelift.dev states it and
  cites the copy-and-patch paper, whose text doesn't contain that figure.
  No current, independent Cranelift-against-LLVM measurement for
  functional-language code was found. Ceiling test B is our substitute.
- **Lean's LLVM backend**: present in the source tree; whether it works or
  is used, not found.
- **Roc**: that its reference counting is Perceus-style, what replaced
  Morphic, which backend ships by default, and any benchmark.
- **Unison**: whether the Chez route is released. The October note had it
  as shelved, from a secondary source.
- **Effekt's LLVM numbers** (the paper's host refused the connection).
- **Chrome's tail-call version**, Firefox's WasmGC version, and browsers'
  actual wasm stack depths.
- **Rocq's `native_compute` and `vm_compute` trust** (the manual page was
  unreachable).
- **OCaml against C** in a cited benchmark; flambda 2's details.
- **From memory, not rechecked for this survey:** that MLton has native, C
  and LLVM code generators; that OCaml's allocation is cheap (a pointer
  bump in the minor heap); that Low\* manages memory by hand; that Effekt's
  and MLton's entries in §2.9's table use LLVM as stated.
- **Lorenzen's later work on borrowing in Koka** was not found.
- **Our own numbers are a month old.** Every share in §3.1 predates the
  inline cell cache's exact count, borrowing B1's merge and all of
  December's library work. The recommendation rests on them; stage 0
  re-measures them first for that reason.
- Fetched pages were read through a summarising tool, so quoted phrases
  are short and may be paraphrases, except where a PDF's text was read
  directly (the Lean, Perceus, evidence-passing, OCaml effects, GHC LLVM,
  copy-and-patch, Crocus and CakeML papers).
