/-
The Lean export (docs/export-lean.md): `pirx export-lean FILE` writes a Lean 4
script in which Lean's own kernel checks every declaration of a kernel file
again. Not trusted: it shares no code with the checking it asks Lean to do.
-/
import Pirx.Export.Lean
