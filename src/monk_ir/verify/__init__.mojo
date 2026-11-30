"""The verifier: every rule of `Module.Valid`, and the rule of the
module's dialect sets. The port of funk's `verify/`."""

from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.func import all_blocks
from monk_ir.verify.module import verify
