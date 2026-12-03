type Bad = new (Bad → Void)
def selfApply: Bad → Void
  | Bad f => f (Bad f)
theorem boom: Void := selfApply (Bad selfApply)
