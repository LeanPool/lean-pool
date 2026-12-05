/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Frozen.Defs.GBranch
public import LeanPool.WaveTurbulence.Frozen.Defs.GBranchToNode
public import LeanPool.WaveTurbulence.Frozen.Defs.GNode
public import LeanPool.WaveTurbulence.Frozen.Defs.Garden
public import LeanPool.WaveTurbulence.Frozen.Defs.GardenSign
public import LeanPool.WaveTurbulence.Frozen.Defs.InstFintypeGBranch
public import LeanPool.WaveTurbulence.Frozen.Defs.Mom
public import LeanPool.WaveTurbulence.Frozen.Defs.OmegaNode

/-!
# phaseProd

Wave B tier B1 (WaveB1-System.lean), source: (file) WAVE-B §2.3; T L545–L564; T Def `defcm`.
Frozen by ruling D7
(`docs/DECISIONS.md#D7`); do not edit.
-/

@[expose] public section

open Finset Set
open scoped ENNReal

namespace WaveTurbulence

section Kernels

variable {w : ℕ}
variable (L γ δ : ℝ) {d : ℕ}

/-- The phase `∏_{𝔫 ∈ 𝒩} e^{πi ζ_𝔫 δ L^{2γ} Ω_𝔫 t_𝔫}` of a vector decoration `k` at times `τ`. -/
noncomputable def phaseProd (G : Garden w) (k : GNode G.tree → Mom d) (τ : GBranch G.tree → ℝ) :
    ℂ :=
  ∏ b : GBranch G.tree, Complex.exp ((Real.pi * ((G.sign b.toNode : ℤˣ) : ℤ) * δ *
    L ^ (2 * γ) * omegaNode G k b * τ b : ℝ) * Complex.I)

end Kernels
end WaveTurbulence
