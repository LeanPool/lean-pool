/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.Garden
public import LeanPool.WaveTurbulence.Frozen.Defs.GardenInstDecidableIsPlain
public import LeanPool.WaveTurbulence.Frozen.Defs.GardenIsPlain
public import LeanPool.WaveTurbulence.Frozen.Defs.IsCouple

/-!
# instDecidableIsCouple

Wave B tier B1 (WaveB1-Core.lean), source: — (Decidable instance for `IsCouple`; no source
object). Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

@[instance_reducible, instance] def instDecidableIsCouple (G : Garden 2) : Decidable (IsCouple
    G) := by
  unfold IsCouple
  infer_instance

end WaveTurbulence
