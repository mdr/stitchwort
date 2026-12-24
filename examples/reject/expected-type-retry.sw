-- expect-error: E-TYPE-MISMATCH
-- The expected type `Int` is used first, so `a := Int`, and then `True`
-- doesn't fit. The application is then elaborated again without it: `True`
-- makes `a` a `Bool`, and the numeral `5`, an earlier argument, can't be one.
-- The first error is reported: that try got past the `5`.
def chooseFirst [a: Type] (x: a) (y: a): a := x

def bad: Int := chooseFirst 5 True
