/-
The `core` modules written in Pirx (docs/core.md, docs/elab.md round 4),
embedded in the binary. Sources: `Pirx/Core/NAME.px`.
-/
namespace Pirx.Elab

-- core modules digest: 5d27756481311011
-- (written by scratch/elab-dev/stamp_core.py: Lake does not track
-- `include_str`, so changing a file in Pirx/Core and running the script
-- changes this line and rebuilds this file)

/-- Module path and source of each `core` module. -/
def coreModuleSources : List (String × String) := [
  ("core.lists", include_str "../Core/lists.px"),
  ("core.maps", include_str "../Core/maps.px"),
  ("core.options", include_str "../Core/options.px"),
  ("core.results", include_str "../Core/results.px"),
  ("core.strings", include_str "../Core/strings.px"),
  ("core.kernel", include_str "../Core/kernel.px")]

end Pirx.Elab
