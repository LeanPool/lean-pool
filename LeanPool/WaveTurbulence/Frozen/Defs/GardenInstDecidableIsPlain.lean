/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.GLeaf
public import LeanPool.WaveTurbulence.Frozen.Defs.Garden
public import LeanPool.WaveTurbulence.Frozen.Defs.GardenIsPlain
public import LeanPool.WaveTurbulence.Frozen.Defs.InstFintypeGLeaf
public import LeanPool.WaveTurbulence.Frozen.Defs.MarkTag

/-!
# Garden.instDecidableIsPlain

Wave B tier B1 (WaveB1-Core.lean), source: — (Decidable instance for `IsPlain`; no source object).
Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

namespace Garden

variable {w : ℕ} (G : Garden w)

@[instance_reducible, instance] def instDecidableIsPlain : Decidable G.IsPlain := by
  unfold IsPlain
  infer_instance

end Garden
end WaveTurbulence
