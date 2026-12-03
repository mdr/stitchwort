type Neg = new (Wrap → Void)
type Wrap = | MkWrap (n: Neg)
def selfApply: Wrap → Void
  | MkWrap (Neg f) => f (MkWrap (Neg f))
theorem boom: Void := selfApply (MkWrap (Neg selfApply))
