/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Statement

/-! # Degree zero in the central-direction criterion -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

theorem zero : Criterion.{u} 0 2 := by
  intro L _ _ d _ _ _ _ D _ _ T a q n p H _ _ hH _ _ _ _ _ hB
  have h0 (x : ℝ ⊗[ℚ] L) : x = 0 := by
    have hx : x ∈ D.filtration.realification.layer (0 + 1) := by
      rw [D.filtration.realification.one_eq_top]
      exact Submodule.mem_top
    rwa [D.filtration.realification.terminal, Submodule.mem_bot] at hx
  have hH' := (Real.exp_pos _).trans_le hH
  have hnonzero : ∃ x, T.observable x ≠ 0 := by
    by_contra! h
    unfold Bias at hB
    simp only [RationalFilteredNilmanifold.Niltest.eval, h, Finset.expect, Finset.sum_const_zero,
      smul_zero, norm_zero] at hB
    exact (Real.exp_pos _).not_ge hB
  refine ⟨⊥, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · apply le_antisymm _ bot_le
      rw [Submodule.span_le]
      rintro _ ⟨_, rfl⟩
      exact Submodule.zero_mem _
    · intro i j
      simpa [rationalLogHeight] using sq_nonneg (p + 2)
  · intro z _ _ u hu
    have hz : z = 1 := NilpotentLieBCHGroup.ext (h0 z.coord)
    obtain ⟨x, hx⟩ := hnonzero
    have h := hu x
    rw [hz, one_smul] at h
    exact mul_right_cancel₀ hx (h.symm.trans (one_mul _).symm)
  · refine ⟨1, traj D T, 1, 1, by simp, ?_, by decide, ?_, ?_, ?_⟩
    · intro α i
      rw [h0 (coefficients _ α), map_zero, Finsupp.zero_apply, abs_zero]
      exact div_nonneg (Real.exp_pos _).le (monomialScale_pos _ (fun _ => hH') _).le
    · rw [Nat.cast_one]
      exact Real.one_le_exp (sq_nonneg _)
    · refine ⟨fun _ => 0, ?_⟩
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_zero]
      rw [h0 (coefficients _ z.1), map_zero, Finsupp.zero_apply, mul_zero]
    · intro α
      rw [h0 (coefficients _ α)]
      exact LieSubalgebra.zero_mem _

end Chowla.StepDrop
