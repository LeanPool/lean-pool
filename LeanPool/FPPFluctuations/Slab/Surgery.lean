/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Slab.Defs
public import LeanPool.FPPFluctuations.Direction.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Geometry
import LeanPool.FPPFluctuations.Slab.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Curves.Subcurve

/-! # The slab comparison on a confined free route -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory
open FPPFluctuations.Strip FPPFluctuations.Direction
open scoped ENNReal

namespace FPPFluctuations.Slab

universe u

/-- A confined free route with endpoint cones gives a rectangle competitor after
replacing the two ends by straight segments. -/
theorem slab_setTime_le_of_confined_route (X : Setting.{u} 1) {M : ℝ} (hM : 0 ≤ M)
    (hX : X.IsUpperBound M) (ω : X.Ω) {s b R : ℝ} (hR : 2 ≤ R) (hs : 2 * R < s) (hb : 2 ≤ b)
    {γ : RectifiableCurve (Pt 1)} (hγ : IsFreeRoute (X.ρ ω) 0 (s • e₁) 1 γ)
    (hwidth : ∀ t ∈ Icc (0 : ℝ) 1, |trv (γ.toFun t)| ≤ b - 2)
    (hcone₀ : ∀ t ∈ Icc (0 : ℝ) 1, R ≤ dist (γ.toFun t) 0 →
      dist (γ.toFun t) 0 / 2 ≤ Pt.lon (γ.toFun t))
    (hcone₁ : ∀ t ∈ Icc (0 : ℝ) 1, R ≤ dist (γ.toFun t) (s • e₁) →
      dist (γ.toFun t) (s • e₁) / 2 ≤ s - Pt.lon (γ.toFun t)) :
    X.setTime M (rectE1 s b) ω 0 (s • e₁) ≤ X.TRV s ω + 1 + 4 * M * R := by
  let f := Pt.lon ∘ γ.toFun
  have hf : ContinuousOn f (Icc 0 1) := Pt.continuous_lon.comp_continuousOn γ.continuousOn
  have hf₀ : f 0 = 0 := by simp [f, hγ.1]
  have hf₁ : f 1 = s := by simp [f, hγ.2.1]
  obtain ⟨u, v, hu, huv, hv, hfa, hfb, hlevels⟩ :=
    slab_exists_longitudinal_cuts hf (a := R) (b := s - R)
      (by rw [hf₀]; linarith) (by linarith) (by rw [hf₁]; linarith)
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
  have hd₀ : dist (0 : Pt 1) (γ.toFun u) ≤ 2 * R := by
    rw [dist_comm]
    by_cases h : R ≤ dist (γ.toFun u) 0
    · have hcone := hcone₀ u hu01 h
      change Pt.lon (γ.toFun u) = R at hfa
      linarith
    · linarith
  have hd₁ : dist (γ.toFun v) (s • e₁) ≤ 2 * R := by
    by_cases h : R ≤ dist (γ.toFun v) (s • e₁)
    · have hcone := hcone₁ v hv01 h
      change Pt.lon (γ.toFun v) = s - R at hfb
      linarith
    · linarith
  let P := rectE1 s b
  let σ := setDensity M (X.ρ ω) P
  let δ := γ.subcurve u v hu huv hv
  have hσ : Measurable (X.ρ ω) := X.measurable_ρ.comp measurable_prodMk_left
  have hmargin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      2 ≤ Pt.lon (δ.toFun t) ∧ Pt.lon (δ.toFun t) ≤ s - 2 ∧
        |trv (δ.toFun t)| ≤ b - 2 := by
    have hp := Infra.Curves.subParam_mapsTo huv ht
    have hl := hlevels _ hp
    change Pt.lon (δ.toFun t) ∈ Icc R (s - R) at hl
    exact ⟨hR.trans hl.1, hl.2.trans (by linarith),
      hwidth _ (Icc_subset_Icc hu hv hp)⟩
  have hδP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : δ.toFun t ∈ P := by
    obtain ⟨h₀, h₁, h₂⟩ := hmargin t ht
    exact ⟨by linarith, by linarith, by linarith⟩
  have hstart : δ.toFun 0 = γ.toFun u := γ.subcurve_start hu huv hv
  have hend : δ.toFun 1 = γ.toFun v := γ.subcurve_end hu huv hv
  have hcost : restrictedInf σ P (γ.toFun u) (γ.toFun v) ≤
      ENNReal.ofReal (X.TRV s ω + 1) := by
    refine (restrictedInf_le_cost δ hstart hend hδP).trans ?_
    have heq : δ.cost (fun x => ENNReal.ofReal (σ x)) =
        δ.cost (fun x => ENNReal.ofReal (X.ρ ω x)) := by
      rw [← setDensity_univ M (X.ρ ω)]
      apply cost_congr_setDensity
      intro t ht
      obtain ⟨h₀, h₁, h₂⟩ := hmargin t ht
      rw [setDensity_univ]
      exact ite_eq_right (slab_not_mem_boundary_layer h₀ h₁ h₂)
    rw [heq, γ.cost_subcurve hσ.ennreal_ofReal hu huv hv]
    change _ ≤ ENNReal.ofReal (passageTime (X.ρ ω) 0 (s • e₁) + 1)
    refine le_trans ?_ hγ.2.2
    change _ ≤ ∫⁻ t, ENNReal.ofReal (X.ρ ω (γ.toFun t)) ∂γ.arcLengthMeasure
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hcostReal : restrictedPassageTime σ P (γ.toFun u) (γ.toFun v) ≤ X.TRV s ω + 1 :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg zero_le_one) hcost
  obtain ⟨h₀, h₁⟩ := slab_rectE1_endpoints (show 0 ≤ s by linarith) (show 0 ≤ b by linarith)
  apply (restrictedPassageTime_le_add (measurable_setDensity M hσ P)
    (setDensity_le (hX ω) P) hM (slab_convex_rectE1 s b)
    (hstart ▸ hδP 0 (by simp)) h₀ (hend ▸ hδP 1 (by simp)) h₁).trans
  have hd := mul_le_mul_of_nonneg_left (add_le_add hd₀ hd₁) hM
  linarith only [hcostReal, hd]

end FPPFluctuations.Slab
