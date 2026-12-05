/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactOscillator
public import LeanPool.C187.C187HilbertFormGraph
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Compact hilbert state -/

@[expose] public section

open Set

namespace C187.PassB

/-- The actual state projection from the antisymmetric form graph is compact
for a confining trap with positive frequencies. -/
theorem isCompactOperator_oscillatorHilbertState {N M : ℕ} {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) :
    IsCompactOperator (oscillatorHilbertState N M ωx ωy) := by
  let J := oscillatorHilbertState N M ωx ωy
  apply (isCompactOperator_iff_image_ball_subset_compact J.toLinearMap zero_lt_one).2
  refine ⟨closure ((fun z : OscillatorGraphSpace N M ↦ z.1) ''
    {z ∈ oscillatorGraph ωx ωy | oscillatorGraphEnergy z ≤ 1}),
    isCompact_closure_oscillatorGraphEnergy_sublevel hx hy zero_le_one, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  apply subset_closure
  refine ⟨oscillatorHilbertData N M z, ⟨z.property, ?_⟩, rfl⟩
  have hzNorm : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact (oscillatorHilbertData_norm_comparison (z : OscillatorHilbertSpace N M)).1.trans
    (by
      rw [Submodule.norm_coe]
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) hzNorm.le 2)

end C187.PassB

end
