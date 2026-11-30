-- expect-error: E-TYPE-MISMATCH
-- `with arithmetic` needs a number underneath.
import Std (Text)

type Name = new Text with arithmetic
