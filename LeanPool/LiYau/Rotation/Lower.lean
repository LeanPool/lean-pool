/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Uniform

/-! # The nilpotent component lowers every bounded quotient -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

theorem nil_bounded (p : Preserves D U) (v : E)
    (b : ∃ C : ℝ, ∀ t : ℝ, ‖U.mkQ (exp (t • D) v)‖ ≤ C) (h : D (D v) ∈ U) :
    D v ∈ U := by
  let : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  obtain ⟨C,c⟩ := b
  by_contra j
  have a : 0 < ‖U.mkQ (D v)‖ :=
    norm_pos_iff.mpr (mt (Submodule.Quotient.mk_eq_zero U).mp j)
  obtain ⟨t,l⟩ := exists_gt ((C + ‖U.mkQ v‖) / ‖U.mkQ (D v)‖)
  have e : U.mkQ (exp (t • D) v - t • D v) = U.mkQ v :=
    (Submodule.Quotient.eq U).mpr (flow_linear p h t)
  rw [map_sub,map_smul,sub_eq_iff_eq_add] at e
  have m := norm_sub_le (U.mkQ (exp (t • D) v)) (U.mkQ v)
  have n : ‖t • U.mkQ (D v)‖ ≤ C + ‖U.mkQ v‖ := by
    have r := m.trans (add_le_add (c t) le_rfl)
    rw [e,add_sub_cancel_left] at r
    exact r
  rw [norm_smul,Real.norm_eq_abs] at n
  exact ((div_lt_iff₀ a).mp l).not_ge ((mul_le_mul_of_nonneg_right (le_abs_self t) a.le).trans n)

theorem nil_lower (p : Preserves D U) (q : Preserves D W) (h : IsNilpotent D)
    (b : ∀ v ∈ W, ∃ C : ℝ, ∀ t : ℝ, ‖U.mkQ (exp (t • D) v)‖ ≤ C) :
    ∀ v ∈ W, D v ∈ U := by
  have a (k : ℕ) (v) (i : v ∈ W) (e : (D^k) v = 0) : D v ∈ U := by
    induction k generalizing v with
    | zero =>
      change v = 0 at e
      simp [e]
    | succ k ih =>
      rw [pow_succ] at e
      exact nil_bounded p v (b v i) (ih _ (q v i) e)
  obtain ⟨m,e⟩ := h
  exact fun v i => a m v i (by rw [e];rfl)

theorem Split.lower (h : Split A S D) (p : Preserves A U) (q : Preserves A W)
    {B : ℝ} (b : ∀ t : ℝ, ‖exp (t • S)‖ ≤ B)
    {K : ℝ} (k : ∀ t : ℝ, ∀ v ∈ W, ‖U.mkQ (exp (t • A) v)‖ ≤ K * ‖U.mkQ v‖) :
    ∀ v ∈ W, D v ∈ U := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  refine nil_lower (h.stable p).2 (h.stable q).2 h.nil (fun v i => ⟨|K| *(B*‖v‖),fun t => ?_⟩)
  have e : exp (t • D) = exp (t • A) * exp ((-t) • S) := by
    rw [← exp_add_of_commute (((show Commute A S by
      rw [h.sum]; exact (Commute.refl _).add_left h.commute.symm).smul_left t).smul_right (-t)),
      neg_smul,← sub_eq_add_neg,← smul_sub,h.sum,add_sub_cancel_left]
  rw [e]
  have z := k t _ ((h.stable q).1.flow (-t) v i)
  exact z.trans (mul_le_mul (le_abs_self K) ((Submodule.Quotient.norm_mk_le U _).trans
    (((exp ((-t) • S)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))))
      (norm_nonneg _) (abs_nonneg _))

end Rotation
end
end LiYau
