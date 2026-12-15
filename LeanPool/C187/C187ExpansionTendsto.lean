/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GroundBranchTaylor

/-! Continuity at the expansion point from a quadratic remainder. -/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace C187

/-- An affine approximation with quadratic error implies continuity at zero. -/
theorem HasQuadraticExpansion.tendsto_at_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {f₀ f₁ : X} (hf : HasQuadraticExpansion f f₀ f₁) :
    Tendsto f (𝓝 0) (𝓝 f₀) := by
  have hId : Tendsto (fun g : ℝ ↦ g) (𝓝 0) (𝓝 0) := tendsto_id
  have hSq : Tendsto (fun g : ℝ ↦ g ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hId.pow 2
  have hBigO : (fun g ↦ f g - f₀ - g • f₁) =O[𝓝 0] (fun g : ℝ ↦ g ^ 2) := hf
  have hRem : Tendsto (fun g ↦ f g - f₀ - g • f₁) (𝓝 0) (𝓝 0) :=
    hBigO.trans_tendsto hSq
  have hLin : Tendsto (fun g : ℝ ↦ g • f₁) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hId.smul (tendsto_const_nhds (x := f₁))
  have hSum := (hRem.add hLin).add (tendsto_const_nhds (x := f₀))
  rw [add_zero, zero_add] at hSum
  exact hSum.congr' (Eventually.of_forall fun g ↦ by
    rw [sub_add_cancel, sub_add_cancel])

end C187
