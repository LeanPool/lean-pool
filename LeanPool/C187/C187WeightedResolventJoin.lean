/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeightedL2

/-! # Weighted resolvent join -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace C187

/-- Transfer the unweighted quadratic resolvent pairing to the adjoint of
the inverse kinetic factor followed by bounded potential restriction. -/
theorem norm_sq_adjoint_boundedDensity_factor {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {W : X → ℝ≥0∞} (hW : Measurable W)
    {C : ℝ≥0} (hC : ∀ x, W x ≤ C)
    {K : X × X → ℝ≥0∞}
    (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hS : S.adjoint = S)
    (hpair : ∀ f : Lp ℂ 2 μ, ‖S f‖ ^ 2 =
      ∫ z, (K z).toReal * RCLike.re (inner ℂ (f z.1) (f z.2)) ∂μ.prod μ)
    (f : Lp ℂ 2 (μ.withDensity W)) :
    ‖((boundedDensityInclusion hC) ∘L S).adjoint f‖ ^ 2 =
      ∫ z, (K z).toReal * RCLike.re (inner ℂ (f z.1) (f z.2))
        ∂(μ.withDensity W).prod (μ.withDensity W) := by
  let A := boundedDensityInclusion (μ := μ) hC
  change ‖(A ∘L S).adjoint f‖ ^ 2 = _
  rw [ContinuousLinearMap.adjoint_comp, hS, ContinuousLinearMap.comp_apply, hpair]
  have hweight : Measurable (fun z : X × X ↦ W z.1 * W z.2) :=
    (hW.comp measurable_fst).mul (hW.comp measurable_snd)
  have hfin (x : X) : W x < ∞ := (hC x).trans_lt ENNReal.coe_lt_top
  have hp : ∀ᵐ z : X × X ∂μ.prod μ, W z.1 * W z.2 < ∞ :=
    ae_of_all _ fun z ↦ ENNReal.mul_lt_top (hfin z.1) (hfin z.2)
  rw [prod_withDensity hW hW, integral_withDensity_eq_integral_toReal_smul hweight hp]
  apply integral_congr_ae
  have hAd := coeFn_adjoint_boundedDensityInclusion (μ := μ) hC hW f
  filter_upwards [
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hAd,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hAd]
    with z h₁ h₂
  change (K z).toReal * RCLike.re (inner ℂ (A.adjoint f z.1) (A.adjoint f z.2)) =
    (W z.1 * W z.2).toReal *
      ((K z).toReal * RCLike.re (inner ℂ (f z.1) (f z.2)))
  rw [h₁, h₂, ← smul_eq_mul ((W z.1).toReal : ℂ) (f z.1),
    ← smul_eq_mul ((W z.2).toReal : ℂ) (f z.2), inner_smul_left, inner_smul_right,
    ENNReal.toReal_mul]
  simp
  ring

end C187
