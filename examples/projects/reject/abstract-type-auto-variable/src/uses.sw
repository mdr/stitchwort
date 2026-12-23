-- The text isn't known here, so the sealed check doesn't compute.
namespace Uses
import Dates (Date)
import Std (Text)

def later (text: Text): Date := Date.of text
