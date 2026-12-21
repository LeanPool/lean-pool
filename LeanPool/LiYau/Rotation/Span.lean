/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Supplement

/-! # Joint boundedness for the span of commuting rotations -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

variable {ι : Type*} (R : ι → E →L[ℝ] E)

omit [FiniteDimensional ℝ E] in
theorem commute_sum (c : ∀ i j, Commute (R i) (R j)) (a b : ι → ℝ) (s t : Finset ι) :
    Commute (∑ i ∈ s, a i • R i) (∑ i ∈ t, b i • R i) :=
  Commute.sum_left _ _ _ (fun i _ =>
    Commute.sum_right _ _ _ (fun j _ => ((c i j).smul_left _).smul_right _))

theorem uniform_sum (c : ∀ i j, Commute (R i) (R j))
    (p : ∀ i, ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖exp (t • R i)‖ ≤ B) (s : Finset ι) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ι → ℝ, ‖exp (∑ i ∈ s, a i • R i)‖ ≤ B := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨‖(1 : Op)‖ + 1,by positivity,fun a => by simp⟩
  | @insert i s j ih =>
    obtain ⟨B,hB,b⟩ := p i
    obtain ⟨C,hC,k⟩ := ih
    refine ⟨B*C,mul_pos hB hC,fun a => ?_⟩
    have e := commute_sum R c a a {i} s
    rw [Finset.sum_singleton] at e
    rw [Finset.sum_insert j,exp_add_of_commute e]
    exact (norm_mul_le _ _).trans (mul_le_mul (b _) (k _) (norm_nonneg _) hB.le)

end Rotation
end
end LiYau
