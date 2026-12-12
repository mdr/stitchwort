def validateTuples (instructions: List Instruction): {Fail} () :=
  instructions.withIndex.forEach ((index, instruction) =>
    Fail.ensure (!instruction.impossible) "instruction ${index + 1} leaves ${instruction.location.value} nowhere")

def validateInstrx (instructions: List Instruction): {Fail} () :=
  instructions.withIndex.forEach ((index, instruction) =>
    Fail.ensure
      (!instruction.impossible)
      "instruction ${index + 1} leaves ${instruction.location.value} nowhere is long")
