/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.SolutionSpace

/-! # Uniform control of compact averages of weak solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic.Localizer
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  {K : TopologicalSpace.Compacts E} {O : Set E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "H" => Lp ℝ 1 ν
variable [Fintype ι] {T : VF E} {X : ι → VF E} {q : ι → Coeff E}
variable [ν.IsAddHaarMeasure] (o : IsOpen O)
  (b : ∀ K : TopologicalSpace.Compacts E, (K : Set E) ⊆ O → Rank T X K)
local notation "W" => solutions ν O T X q
include o b

theorem mass_control (j : (K : Set E) ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : W, ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ K →
      ‖∫ y in L, v.val y ∂ν‖ ≤ C * ‖v‖ * ν.real L := by
  let _ : CompleteSpace (W) := completeSpace_coe_iff_isComplete.mpr
    (solutions_closed ν O T X q).isComplete
  choose F a using fun L : TopologicalSpace.Compacts E =>
    test_functional (ν:=ν) (continuous_const (y:=(1:ℝ))) L
  let S := {L : TopologicalSpace.Compacts E // (L : Set E) ⊆ K}
  let P : S → (W) →L[ℝ] ℝ := fun L =>
    (ν.real L.val)⁻¹ • (F L.val).comp (W).subtypeL
  have e (v : W) (L : S) :
      ‖P L v‖ = ‖∫ y in L.val, v.val y ∂ν‖ / ν.real L.val := by
    change ‖(ν.real L.val)⁻¹ • F L.val v.val‖ = _
    rw [norm_smul,a,Real.norm_of_nonneg (by positivity : 0 ≤ (ν.real L.val)⁻¹),div_eq_inv_mul]
    simp
  have d (v : W) : ∃ C, ∀ L, ‖P L v‖ ≤ C := by
    obtain ⟨g,h,l⟩ := solution_rep o b v
    obtain ⟨M,m⟩ := K.isCompact.exists_bound_of_continuousOn
      (show ContinuousOn g K from fun x i => (l x (j i)).continuousAt.continuousWithinAt)
    refine ⟨max M 0,fun L => ?_⟩
    rw [e,integral_congr_ae (h.filter_mono (ae_mono (Measure.restrict_mono
      (L.property.trans j) le_rfl)))]
    by_cases i : ν.real L.val = 0
    · simp [i]
    exact (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm i))).mpr
      (norm_setIntegral_le_of_norm_le_const L.val.isCompact.measure_lt_top fun x hx =>
        (m x (L.property hx)).trans (le_max_left _ _))
  obtain ⟨C,c⟩ := banach_steinhaus d
  refine ⟨max C 0,le_max_right _ _,fun v L i => ?_⟩
  by_cases z : ν.real L = 0
  · have l : ν L = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp z |>.resolve_right L.isCompact.measure_lt_top.ne
    simp [l,measureReal_def]
  rw [← div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm z)),← e v ⟨L,i⟩]
  exact ((P ⟨L,i⟩).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((c _).trans (le_max_left _ _)) (norm_nonneg _))

end
end LiYau.Subelliptic.Localizer
