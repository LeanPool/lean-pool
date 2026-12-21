/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Adapted.Basis
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHQuotientLocalIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-sided metric comparison on the same quotient -/

@[expose] public noncomputable section
open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem comparison_cost (hp : 0 ≤ p) : ((p + 3) ^ 5 + 2) ^ 2 ≤ (p + 3) ^ 11 := by
  have h : 1 ≤ p + 3 := by linarith
  have h₁ : p + 3 ≤ (p + 3) ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ 5 by decide)
  calc
    _ ≤ 3 * ((p + 3) ^ 5) ^ 2 := by nlinarith [show 3 ≤ (p + 3) ^ 5 by linarith]
    _ ≤ (p + 3) * ((p + 3) ^ 5) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

namespace Control

variable (A : Control D p d)

/-- A coordinate change controls both quotient distances. The arguments
are the very same cosets in both metrics. -/
theorem compare_dist (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((p + 3) ^ 11) * @dist A.model.Space A.model.metricSpace.toDist x y ∧
    @dist A.model.Space A.model.metricSpace.toDist x y ≤
      exp ((p + 3) ^ 11) * @dist D.Space D.metricSpace.toDist x y := by
  have hp := A.nonneg
  let B : ℝ≥0 := ⟨exp ((p + 3) ^ 5), (exp_pos _).le⟩
  have hb : p + 1 ≤ (p + 3) ^ 5 := by
    have h : p + 3 ≤ (p + 3) ^ 5 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith : 1 ≤ p + 3) (show 1 ≤ 5 by decide)
    linarith
  have hd : (Fintype.card (Fin d) : ℝ) ≤ (p + 3) ^ 5 := by
    rw [Fintype.card_fin]
    linarith [A.original.1]
  have h₁ (i j : Fin d) :
      |(D.basis.baseChange ℝ).repr ((A.basis.baseChange ℝ) j) i| ≤ B := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_one]
    exact (A.forward j i).abs_real_le.trans
      ((ceil_exp_le_exp_add_one hp).trans (exp_le_exp.mpr hb))
  have h₂ (j i : Fin d) :
      |(A.basis.baseChange ℝ).repr ((D.basis.baseChange ℝ) i) j| ≤ B := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_one]
    exact (A.backward i j).abs_real_le.trans A.inverse_bound
  have h := NilpotentLieBCHGroup.basisQuotientDist_exp_compare
    (A.basis.baseChange ℝ) (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 B (by positivity : 0 ≤ (p + 3) ^ 5)
    hd hd le_rfl h₁ h₂ x y
  have he := exp_le_exp.mpr (comparison_cost hp)
  constructor
  · let _ := A.model.metricSpace
    exact h.1.trans (mul_le_mul_of_nonneg_right he (@dist_nonneg A.model.Space _ x y))
  let _ := D.metricSpace
  exact h.2.trans (mul_le_mul_of_nonneg_right he (@dist_nonneg D.Space _ x y))

theorem original_dist_le (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((p + 3) ^ 11) * @dist A.model.Space A.model.metricSpace.toDist x y :=
  (A.compare_dist x y).1

theorem adapted_dist_le (x y : D.Space) :
    @dist A.model.Space A.model.metricSpace.toDist x y ≤
      exp ((p + 3) ^ 11) * @dist D.Space D.metricSpace.toDist x y :=
  (A.compare_dist x y).2

end Control
end Chowla.Adapted
