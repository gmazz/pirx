/-
The kernel: the small trusted type checker (docs/kernel.md) and its text
format (docs/kernel-format.md). Only `Pirx/Kernel/Text.lean` knows the format.
-/
import Pirx.Kernel.Level
import Pirx.Kernel.Term
import Pirx.Kernel.Env
import Pirx.Kernel.Reduce
import Pirx.Kernel.DefEq
import Pirx.Kernel.Infer
import Pirx.Kernel.Inductive
import Pirx.Kernel.Text
