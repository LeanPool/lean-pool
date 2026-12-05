/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import Mathlib.Basic.Complex.Basic
public import LeanPool.WaveTurbulence.Frozen.Defs.GBranch
public import LeanPool.WaveTurbulence.Frozen.Defs.GBranchToNode
public import LeanPool.WaveTurbulence.Frozen.Defs.Garden
public import LeanPool.WaveTurbulence.Frozen.Defs.GardenSign
public import LeanPool.WaveTurbulence.Frozen.Defs.InstFintypeGBranch

/-!
# Garden.zeta

Wave B tier B1 (WaveB1-Core.lean), source: T Def `defgarden`. Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set

namespace WaveTurbulence

namespace Garden

variable {w : ℕ} (G : Garden w)

/-- `ζ(𝒢) = ∏_{𝔫 ∈ 𝒩} (i ζ_𝔫)` (T Def `defgarden`). -/
noncomputable def zeta : ℂ :=
  ∏ b : GBranch G.tree, (Complex.I * (((G.sign b.toNode : ℤˣ) : ℤ) : ℂ))

end Garden
end WaveTurbulence
