def validateInstructions (instructions: List Instruction): {Fail} () :=
  instructions.withIndex.forEach (match
    | (index, instruction) =>
      Fail.ensure (!instruction.impossible) "instruction ${index + 1} leaves ${instruction.location.value} nowhere")
