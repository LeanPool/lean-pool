/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.OneSidedOrbitClock

/-! # Density-weighted stationarity at nonnegative physical times -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction NNReal

namespace C201.AppendixB.SpeedChange.OneSided

variable {Ω : Type*} [TopologicalSpace Ω]
variable (φ : Flow ℝ≥0 Ω) (ρ : Ω →ᵇ ℝ) {m : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x)

theorem orbit_average_defect (f : Ω →ᵇ ℝ) (x : Ω) (t : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) :
    ‖∫ s in 0..R,
          ρ (φ s.toNNReal x) *
            (f (changedFlow φ ρ hm hρ t (φ s.toNNReal x)) - f (φ s.toNNReal x))‖ ≤
      2 * ‖f‖ * (t : ℝ) := by
  let e := evaluation φ
  let g := f.compContinuous e
  have H :=
    SpeedChange.orbit_average_defect (translation Ω) (liftedDensity φ ρ) hm
      (fun q => hρ (e q)) g (0, x) (t : ℝ) R
  have He (s : ℝ) : (translation Ω) s (0, x) = (s, x) := by
    change (s + 0, x) = (s, x)
    rw [add_zero]
  have E :
    (∫ s in 0..R,
        liftedDensity φ ρ ((translation Ω) s (0, x)) *
          (g (liftedFlow φ ρ hm hρ (t : ℝ) ((translation Ω) s (0, x))) -
            g ((translation Ω) s (0, x)))) =
      ∫ s in 0..R,
        ρ (φ s.toNNReal x) *
          (f (changedFlow φ ρ hm hρ t (φ s.toNNReal x)) - f (φ s.toNNReal x)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs₀ := (uIcc_of_le hR ▸ hs : s ∈ Icc 0 R).1
    dsimp only
    rw [He s]
    change
      ρ (evaluation φ (s, x)) *
          (f (evaluation φ (liftedFlow φ ρ hm hρ (t : ℝ) (s, x))) - f (evaluation φ (s, x))) =
        _
    rw [lift_evaluation φ ρ hm hρ (s, x) hs₀ t]
    rfl
  rw [← E]
  apply H.trans
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (f.norm_compContinuous_le e) (by norm_num)) t.2

variable [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (hφ : ∀ s, MeasurePreserving (φ s) μ μ)

include hφ in
private theorem stationary_orbit_average (h : Ω →ᵇ ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, (∫ s in 0..R, h (φ s.toNNReal x)) ∂μ) = R * ∫ x, h x ∂μ := by
  let F : Ω × ℝ → ℝ := fun p => h (φ p.2.toNNReal p.1)
  have hF : Continuous F :=
    h.continuous.comp
      (φ.continuous (continuous_real_toNNReal.comp continuous_snd) continuous_fst)
  have hi : Integrable F (μ.prod (volume.restrict (Ioc 0 R))) :=
    Integrable.of_bound hF.aestronglyMeasurable ‖h‖
      (ae_of_all _ fun p => h.norm_coe_le_norm _)
  have hf (s : ℝ) : (∫ x, h (φ s.toNNReal x) ∂μ) = ∫ x, h x ∂μ := by
    calc
      _ = ∫ x, h x ∂μ.map (φ s.toNNReal) :=
        (integral_map (hφ s.toNNReal).aemeasurable h.continuous.aestronglyMeasurable).symm
      _ = _ := by rw [(hφ s.toNNReal).map_eq]
  simp_rw [intervalIntegral.integral_of_le hR]
  rw [integral_integral_swap (μ := μ) (ν := volume.restrict (Ioc 0 R)) (f :=
      fun (x : Ω) (s : ℝ) => h (φ s.toNNReal x)) hi]
  simp_rw [hf]
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const]
  simp

include hφ in
theorem weighted_integral_invariant (f : Ω →ᵇ ℝ) (t : ℝ≥0) :
    (∫ x, ρ x * f (changedFlow φ ρ hm hρ t x) ∂μ) = ∫ x, ρ x * f x ∂μ := by
  let T : C(Ω, Ω) := ⟨changedFlow φ ρ hm hρ t, (changedFlow φ ρ hm hρ).continuous_toFun t⟩
  let u := ρ * f.compContinuous T
  let v := ρ * f
  let h := u - v
  let D := ∫ x, h x ∂μ
  have hav (R : ℝ) (hR : 0 ≤ R) : R * |D| ≤ 2 * ‖f‖ * (t : ℝ) := by
    have bnd (x : Ω) : ‖∫ s in 0..R, h (φ s.toNNReal x)‖ ≤ 2 * ‖f‖ * (t : ℝ) := by
      change
        ‖∫ s in 0..R,
              ρ (φ s.toNNReal x) * f (changedFlow φ ρ hm hρ t (φ s.toNNReal x)) -
                ρ (φ s.toNNReal x) * f (φ s.toNNReal x)‖ ≤
          _
      simpa only [mul_sub] using orbit_average_defect φ ρ hm hρ f x t hR
    have H := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ bnd)
    rw [stationary_orbit_average φ μ hφ h hR] at H
    simpa only [D, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR, probReal_univ, mul_one] using
      H
  have hz : D = 0 := by
    by_contra hn
    have hd := abs_pos.mpr hn
    let C := 2 * ‖f‖ * (t : ℝ)
    have hC : 0 ≤ C := by positivity
    have H := hav ((C + 1) / |D|) (div_nonneg (by positivity) hd.le)
    rw [div_mul_cancel₀ _ hd.ne'] at H
    change C + 1 ≤ C at H
    linarith
  change (∫ x, u x ∂μ) = ∫ x, v x ∂μ
  exact sub_eq_zero.mp ((integral_sub (u.integrable μ) (v.integrable μ)).symm.trans hz)

variable [HasOuterApproxClosed Ω]

include hφ in
/-- Density-weighted stationarity of the physical one-sided flow at each nonnegative time. -/
theorem measurePreserving_changedFlow (t : ℝ≥0) :
    MeasurePreserving (changedFlow φ ρ hm hρ t) (normalizedDensityMeasure ρ μ)
      (normalizedDensityMeasure ρ μ) := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (ρ x)
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal (ρ.integrable μ).hasFiniteIntegral
  let T := changedFlow φ ρ hm hρ t
  have hT : Measurable T := ((changedFlow φ ρ hm hρ).continuous_toFun t).measurable
  have hweight (g : Ω → ℝ) : (∫ x, g x ∂ν) = ∫ x, ρ x * g x ∂μ := by
    have H :=
      integral_withDensity_eq_integral_toReal_smul (μ := μ) (f := fun x =>
        ENNReal.ofReal (ρ x)) (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g
    simpa only [ν, ENNReal.toReal_ofReal ((hm.trans_le (hρ _)).le), smul_eq_mul] using H
  have hpres : MeasurePreserving T ν ν := by
    refine ⟨hT, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
    rw [integral_map hT.aemeasurable f.continuous.aestronglyMeasurable, hweight, hweight]
    exact weighted_integral_invariant φ ρ hm hρ μ hφ f t
  exact hpres.smul_measure (ν univ)⁻¹

end C201.AppendixB.SpeedChange.OneSided
