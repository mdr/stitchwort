type JobId = new Nat
type MechanicId = new Nat

def assigned (job: JobId) (mechanic: MechanicId): Text := "job ${job} for mechanic ${mechanic}"

def asked (job: JobId) (mechanic: MechanicId): Text := assigned mechanic job
