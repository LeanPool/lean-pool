/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelPair

/-! # Restriction to an open subspace in L² -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}

/-- The reference measure on the subtype obtained by pulling back along the inclusion. -/
abbrev subMeasure (μ : Measure X) (U : Set X) : Measure U :=
  Measure.comap Subtype.val μ

omit [MetricSpace X]
variable (i : MeasurableSet U)

theorem sub_preserving (μ : Measure X) (i : MeasurableSet U) :
    MeasurePreserving (Subtype.val : U → X) (subMeasure μ U) (μ.restrict U) :=
  ⟨measurable_subtype_coe, map_comap_subtype_coe i μ⟩

theorem restrict_le_one (μ : Measure X) (U : Set X) :
    μ.restrict U ≤ (1 : ENNReal) • μ := by simpa using Measure.restrict_le_self (μ := μ) (s := U)

/-- Restrict an L² function to a measurable subset with its induced measure. -/
def cutL2 (i : MeasurableSet U) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (subMeasure μ U) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Subtype.val (sub_preserving μ i)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (restrict_le_one μ U))

theorem cutL2_ae (v : Lp ℝ 2 μ) :
    ⇑(cutL2 i v) =ᵐ[subMeasure μ U] fun x => v x.val := by
  let w : Lp ℝ 2 (μ.restrict U) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (restrict_le_one μ U) v
  apply (Lp.coeFn_compMeasurePreserving w (sub_preserving μ i)).trans
  exact (ae_restrict_iff_subtype i (p := fun x => w x = v x)).mp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (restrict_le_one μ U) v)

theorem cutL2_inner (u v : Lp ℝ 2 μ) (e : ∀ᵐ x ∂μ, x ∉ U → v x = 0) :
    inner ℝ (cutL2 i u) (cutL2 i v) = inner ℝ u v := by
  have j : ∀ᵐ x ∂μ, x ∉ U → inner ℝ (u x) (v x) = 0 := by
    filter_upwards [e] with x hx h'
    rw [hx h',inner_zero_right]
  rw [L2.inner_def,L2.inner_def,← setIntegral_eq_integral_of_ae_compl_eq_zero j,
    ← integral_subtype_comap i]
  apply integral_congr_ae
  filter_upwards [cutL2_ae i u,cutL2_ae i v] with x hx hy
  rw [hx,hy]

include i in
theorem cutL2_norm (v : Lp ℝ 2 μ) (e : ∀ᵐ x ∂μ, x ∉ U → v x = 0) :
    ‖cutL2 i v‖ = ‖v‖ := by
  have a := cutL2_inner i v v e
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a

end
end LiYau.FormData
