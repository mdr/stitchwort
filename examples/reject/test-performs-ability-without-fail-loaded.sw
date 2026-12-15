-- expect-error: E-ABILITY
-- A test that performs an ability is checked again through
-- `Std.Fail.testOutcome`, whose library file nothing in the source names.
-- It loads with the test, so the error is the ability's, not an internal
-- one about an unloaded file (SW-7006).
test "prints" := IO.print "x"
