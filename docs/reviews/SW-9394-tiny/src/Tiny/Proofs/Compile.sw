namespace Tiny.Proofs
import Std (Array, Bool, List, Nat, Result)
import Tiny (..)
import Tiny.Spec (..)

--| `part` is in `code`, from position `at` on.
def Holds (code: Array Instr) (at: Nat) (part: List Instr): Prop := match part with
  | [] => Unit
  | [instr, ..rest] => code.get at = Some instr ∧ Holds code (at + 1) rest

theorem holdsAppend ∀ (code: Array Instr) (at: Nat) (xs ys: List Instr)
    (h: Holds code at (xs ++ ys)):
    Holds code at xs ∧ Holds code (at + xs.length) ys :=
  match xs with
    | [] => Both byComputing h
    | [x, ..rest] =>
      let (here, there) := holdsAppend code (at + 1) rest ys h.right
      Both (Both h.left here) (rewrite (arithmetic: at + [x, ..rest].length = at + 1 + rest.length) then there)

--| The machine, run from `machine` for some number of steps, halts as `halt`.
def Leads (code: Array Instr) (machine: Machine) (halt: Halt): Prop := ∃ (steps: Nat) => machine.run code steps = halt

theorem afterStep ∀ (code: Array Instr) (machine next: Machine) (instr: Instr) (halt: Halt)
    (here: code.get machine.at = Some instr)
    (obeyed: machine.obey instr = Running next)
    (more: Leads code next halt):
    Leads code machine halt :=
  let (steps, runs) := more
  (Succ steps, rewrite here, obeyed then runs)

theorem atCrash ∀ (code: Array Instr) (machine: Machine) (instr: Instr) (crash: Crash)
    (here: code.get machine.at = Some instr)
    (obeyed: machine.obey instr = Crashed crash):
    Leads code machine (Failed crash machine.printed) :=
  (1, rewrite here, obeyed)

--| What is left to show once an expression's code has run: from its end, with
--| the value on the stack, the machine halts as `halt`; or `halt` is its error.
def AfterExpr (code: Array Instr) (result: Result Value RunError) (end: Nat) (stack: List Value)
    (state: State) (halt: Halt):
    Prop :=
  match result with
    | Ok value => Leads code { at = end, stack = [value, ..stack], vars = state.vars, printed = state.printed } halt
    | Err error => halt = Failed (Error error) state.printed

theorem exprLeads ∀ (code: Array Instr) (expr: Expr) (at end: Nat) (stack: List Value) (state: State) (halt: Halt)
    (here: Holds code at expr.compile)
    (ends: end = at + expr.compile.length)
    (after: AfterExpr code (expr.eval state.vars) end stack state halt):
    Leads code { at, stack, vars = state.vars, printed = state.printed } halt :=
  match expr with
    | Lit v => rewrite ends at after then afterStep code _ _ (Push v) halt here.left byComputing after
    | Var name =>
      match found: state.vars.get name with
        | Some v => rewrite ends at after then afterStep code _ _ (Load name) halt here.left (rewrite found) after
        | None => rewrite after then atCrash code _ (Load name) (Error (Unset name)) here.left (rewrite found)
    | Bin op l r =>
      let (codeL, more) := holdsAppend code at l.compile (r.compile ++ [Operate op]) here
      let (codeR, last) := holdsAppend code (at + l.compile.length) r.compile [Operate op] more
      let ends2: end = at + l.compile.length + r.compile.length + 1 :=
        arithmetic [List.lengthAppend l.compile (r.compile ++ [Operate op]), List.lengthAppend r.compile [Operate op]]
      exprLeads code l at
        (at + l.compile.length)
        stack
        state
        halt
        codeL
        byComputing
        (match l.eval state.vars with
          | Err e => after
          | Ok a =>
            exprLeads code r
              (at + l.compile.length)
              (at + l.compile.length + r.compile.length)
              [a, ..stack]
              state
              halt
              codeR
              byComputing
              (match r.eval state.vars with
                | Err e => after
                | Ok b =>
                  match applied: op.apply a b with
                    | Ok v => afterStep code _ _ (Operate op) halt last.left (rewrite applied, ends2) after
                    | Err e => rewrite after then atCrash code _ (Operate op) (Error e) last.left (rewrite applied)))
    | Not inner =>
      let (codeInner, last) := holdsAppend code at inner.compile [Flip] here
      let ends2: end = at + inner.compile.length + 1 := arithmetic [List.lengthAppend inner.compile [Flip]]
      exprLeads code inner at
        (at + inner.compile.length)
        stack
        state
        halt
        codeInner
        byComputing
        (match inner.eval state.vars with
          | Err e => after
          | Ok (Truth b) => afterStep code _ _ Flip halt last.left (rewrite ends2) after
          | Ok (Number n) => rewrite after then atCrash code _ Flip _ last.left byComputing)
    | AndAlso l r =>
      let tail := [Jump 1, Push (Truth False)]
      let (codeL, more) := holdsAppend code at l.compile [JumpIfFalse (r.compile.length + 1), ..r.compile ++ tail] here
      let (codeR, last) := holdsAppend code (at + l.compile.length + 1) r.compile tail more.right
      let ends2: end = at + l.compile.length + 1 + r.compile.length + 2 :=
        arithmetic [
          List.lengthAppend l.compile [JumpIfFalse (r.compile.length + 1), ..r.compile ++ tail],
          List.lengthAppend r.compile tail
        ]
      exprLeads code l at
        (at + l.compile.length)
        stack
        state
        halt
        codeL
        byComputing
        (match l.eval state.vars with
          | Err e => after
          | Ok (Number n) => rewrite after then atCrash code _ (JumpIfFalse _) _ more.left byComputing
          | Ok (Truth False) =>
            afterStep code _ _
              (JumpIfFalse _)
              halt
              more.left
              byComputing
              (afterStep code _ _ (Push (Truth False)) halt last.right.left (rewrite ends2) after)
          | Ok (Truth True) =>
            afterStep code _ _
              (JumpIfFalse _)
              halt
              more.left
              byComputing
              (exprLeads code r
                (at + l.compile.length + 1) _
                stack
                state
                halt
                codeR
                byComputing
                (match r.eval state.vars with
                  | Err e => after
                  | Ok v => afterStep code _ _ (Jump 1) halt last.left (rewrite ends2) after)))
    | OrElse l r =>
      let (codeL, more) :=
        holdsAppend code at l.compile [JumpIfFalse 2, Push (Truth True), Jump r.compile.length, ..r.compile] here
      let ends2: end = at + l.compile.length + 3 + r.compile.length :=
        arithmetic [List.lengthAppend l.compile [JumpIfFalse 2, Push (Truth True), Jump r.compile.length, ..r.compile]]
      exprLeads code l at
        (at + l.compile.length)
        stack
        state
        halt
        codeL
        byComputing
        (match l.eval state.vars with
          | Err e => after
          | Ok (Number n) => rewrite after then atCrash code _ (JumpIfFalse _) _ more.left byComputing
          | Ok (Truth True) =>
            afterStep code _ _
              (JumpIfFalse _)
              halt
              more.left
              byComputing
              (afterStep code _ _
                (Push (Truth True))
                halt
                more.right.left
                byComputing
                (afterStep code _ _ (Jump r.compile.length) halt more.right.right.left (rewrite ends2) after))
          | Ok (Truth False) =>
            afterStep code _ _
              (JumpIfFalse _)
              halt
              more.left
              byComputing
              (exprLeads code r (at + l.compile.length + 3) end stack state halt more.right.right.right ends2 after))

theorem holdsWithin ∀ (before part: List Instr): Holds (before ++ part).toArray before.length part := match part with
  | [] => byComputing
  | [instr, ..rest] =>
    let further := holdsWithin (before ++ [instr]) rest
    Both
      (Std.Bytes.getAfterLength before rest instr)
      (rewrite List.appendAssoc before [instr] rest, List.lengthAppend before [instr] at further then further)

theorem holdsAll ∀ (part: List Instr): Holds part.toArray 0 part := holdsWithin [] part

theorem atEnd ∀ (part: List Instr) (stack: List Value) (vars: Vars) (printed: List Value):
    Leads part.toArray
      { at = part.length, stack, vars, printed }
      (Completed { at = part.length, stack, vars, printed }) :=
  (1, rewrite List.getPast part part.length (Nat.leRefl _))

theorem compiledExpressionGivesItsValue: CompiledExpressionGivesItsValue := expr stack vars printed =>
  let code := expr.compile
  let leads := (halt: Halt) =>
    exprLeads code.toArray expr 0 code.length stack { vars, printed } halt (holdsAll code) byComputing
  match expr.eval vars with
    | Ok value => leads _ (atEnd code [value, ..stack] vars printed)
    | Err error => leads _ byComputing

--| As [`AfterExpr`], once a statement's code has run. A run that was given too
--| few turns leaves nothing to show.
def AfterRun (code: Array Instr) (outcome: Outcome) (end: Nat) (stack: List Value) (halt: Halt): Prop :=
  match outcome with
    | Finished state => Leads code { at = end, stack, vars = state.vars, printed = state.printed } halt
    | Stopped error printed => error ≠ TooManyTurns ∧ halt = Failed (Error error) printed

theorem stmtLeads ∀ (code: Array Instr) (stmt: Stmt) (turns at end: Nat) (stack: List Value) (state: State) (halt: Halt)
    (here: Holds code at stmt.compile)
    (ends: end = at + stmt.compile.length)
    (after: AfterRun code (stmt.run turns state) end stack halt):
    Leads code { at, stack, vars = state.vars, printed = state.printed } halt :=
  match stmt with
    | Assign name value =>
      let (codeValue, last) := holdsAppend code at value.compile [Store name] here
      let ends2: end = at + value.compile.length + 1 := arithmetic [List.lengthAppend value.compile [Store name]]
      exprLeads code value at _ stack state halt codeValue byComputing
        (match value.eval state.vars with
          | Err e => after.right
          | Ok v => afterStep code _ _ (Store name) halt last.left (rewrite ends2) after)
    | Print value =>
      let (codeValue, last) := holdsAppend code at value.compile [Write] here
      let ends2: end = at + value.compile.length + 1 := arithmetic [List.lengthAppend value.compile [Write]]
      exprLeads code value at _ stack state halt codeValue byComputing
        (match value.eval state.vars with
          | Err e => after.right
          | Ok v => afterStep code _ _ Write halt last.left (rewrite ends2) after)
    | If condition yes no =>
      let asks := condition.compile
      let yesCode := Stmt.compileAll yes
      let noCode := Stmt.compileAll no
      let (codeTest, more) :=
        holdsAppend code at asks [JumpIfFalse (yesCode.length + 1), ..yesCode ++ [Jump noCode.length, ..noCode]] here
      let (codeYes, last) := holdsAppend code (at + asks.length + 1) yesCode [Jump noCode.length, ..noCode] more.right
      let ends2: end = at + asks.length + 1 + yesCode.length + 1 + noCode.length :=
        arithmetic [
          List.lengthAppend asks [JumpIfFalse (yesCode.length + 1), ..yesCode ++ [Jump noCode.length, ..noCode]],
          List.lengthAppend yesCode [Jump noCode.length, ..noCode]
        ]
      exprLeads code condition at _ stack state halt codeTest byComputing
        (match condition.eval state.vars with
          | Err e => after.right
          | Ok (Number n) => rewrite after.right then atCrash code _ (JumpIfFalse _) _ more.left byComputing
          | Ok (Truth False) =>
            afterStep code _ _
              (JumpIfFalse _)
              halt
              more.left
              byComputing
              (stmtsLead code no turns
                (at + asks.length + 1 + yesCode.length + 1)
                end
                stack
                state
                halt
                last.right
                ends2
                after)
          | Ok (Truth True) =>
            afterStep code _ _
              (JumpIfFalse _)
              halt
              more.left
              byComputing
              (stmtsLead code yes turns
                (at + asks.length + 1) _
                stack
                state
                halt
                codeYes
                byComputing
                (match Stmt.runAll yes turns state with
                  | Stopped e printed => after
                  | Finished next => afterStep code _ _ (Jump noCode.length) halt last.left (rewrite ends2) after)))
    | While condition body =>
      let asks := condition.compile
      let bodyCode := Stmt.compileAll body
      let back := asks.length + 1 + bodyCode.length
      let (codeTest, more) :=
        holdsAppend code at asks [JumpIfFalse (bodyCode.length + 1), ..bodyCode ++ [JumpBack back]] here
      let (codeBody, last) := holdsAppend code (at + asks.length + 1) bodyCode [JumpBack back] more.right
      let ends2: end = at + asks.length + 1 + bodyCode.length + 1 :=
        arithmetic [
          List.lengthAppend asks [JumpIfFalse (bodyCode.length + 1), ..bodyCode ++ [JumpBack back]],
          List.lengthAppend bodyCode [JumpBack back]
        ]
      exprLeads code condition at _ stack state halt codeTest byComputing
        (match condition.eval state.vars with
          | Err e => after.right
          | Ok (Number n) => rewrite after.right then atCrash code _ (JumpIfFalse _) _ more.left byComputing
          | Ok (Truth False) => afterStep code _ _ (JumpIfFalse _) halt more.left (rewrite ends2) after
          | Ok (Truth True) =>
            afterStep code _ _
              (JumpIfFalse _)
              halt
              more.left
              byComputing
              (match turns with
                | Zero => (after.left byComputing).impossible
                | Succ fewer =>
                  stmtsLead code body fewer
                    (at + asks.length + 1) _
                    stack
                    state
                    halt
                    codeBody
                    byComputing
                    (match Stmt.runAll body fewer state with
                      | Stopped e printed => after
                      | Finished next =>
                        afterStep code _ _
                          (JumpBack back)
                          halt
                          last.left
                          (rewrite (arithmetic: at + asks.length + 1 + bodyCode.length - back = at))
                          (stmtLeads code (While condition body) fewer at end stack next halt here ends after))))

theorem stmtsLead ∀ (code: Array Instr) (stmts: List Stmt) (turns at end: Nat) (stack: List Value)
    (state: State) (halt: Halt)
    (here: Holds code at (Stmt.compileAll stmts))
    (ends: end = at + (Stmt.compileAll stmts).length)
    (after: AfterRun code (Stmt.runAll stmts turns state) end stack halt):
    Leads code { at, stack, vars = state.vars, printed = state.printed } halt :=
  match stmts with
    | [] => rewrite ends at after then after
    | [first, ..rest] =>
      let (codeFirst, codeRest) := holdsAppend code at first.compile (Stmt.compileAll rest) here
      let ends2: end = at + first.compile.length + (Stmt.compileAll rest).length :=
        arithmetic [List.lengthAppend first.compile (Stmt.compileAll rest)]
      stmtLeads code first turns at _ stack state halt codeFirst byComputing
        (match first.run turns state with
          | Stopped e printed => after
          | Finished next => stmtsLead code rest turns _ end stack next halt codeRest ends2 after)

theorem compiledProgramDoesTheSame: CompiledProgramDoesTheSame := program turns =>
  let code := Stmt.compileAll program
  let leads := (halt: Halt) =>
    stmtsLead code.toArray program turns 0 code.length [] State.start halt (holdsAll code) byComputing
  match Stmt.runAll program turns State.start with
    | Finished { vars, printed } => leads _ (atEnd code [] vars printed)
    | Stopped error printed => enough => leads _ (Both enough byComputing)
