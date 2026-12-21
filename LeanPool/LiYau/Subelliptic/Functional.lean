/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Interior

/-! # Continuous testing on L¹ over compact sets -/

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

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem test_functional {φ : E → ℝ} (a : Continuous φ) (K : TopologicalSpace.Compacts E) :
    ∃ L : (H) →L[ℝ] ℝ, ∀ w, L w = ∫ y in K, w y * φ y ∂ν := by
  obtain ⟨C,c⟩ := K.isCompact.exists_bound_of_continuousOn a.continuousOn
  have b : ∀ᵐ y ∂ν.restrict (K : Set E), ‖φ y‖ ≤ C :=
    (ae_restrict_mem K.isCompact.measurableSet).mono fun _ i => c _ i
  have h (w : H) : IntegrableOn (fun y => w y * φ y) K ν :=
    (L1.integrable_coeFn w).restrict.mul_bdd a.aestronglyMeasurable b
  let L : (H) →ₗ[ℝ] ℝ := {
    toFun := fun w => ∫ y in K, w y * φ y ∂ν
    map_add' := by
      intro v w
      rw [← integral_add (h v) (h w)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add v w)] with y hy
      rw [hy,Pi.add_apply,add_mul]
    map_smul' := by
      intro r v
      simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul r v)] with y hy
      simp [hy,mul_assoc] }
  have m (v : H) : ‖L v‖ ≤ max C 0 * ‖v‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have i := (L1.integrable_coeFn v).norm
    rw [L1.norm_eq_integral_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (s:=(K:Set E)) i (Eventually.of_forall fun _ => norm_nonneg _))
        (le_max_right C 0))
    rw [← integral_const_mul]
    apply integral_mono_ae (h v).norm (i.restrict.const_mul _)
    filter_upwards [b] with y hy
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hy.trans (le_max_left _ _)) (norm_nonneg _)
  exact ⟨L.mkContinuous _ m,fun _ => rfl⟩

end
end LiYau.Subelliptic.Localizer
