/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.PositiveOrbitClock
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Density-weighted stationarity of the actual inverse-clock flow -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

namespace C201.AppendixB.SpeedChange

variable {Ω : Type*} [TopologicalSpace Ω]
variable (φ : Flow ℝ Ω) (ρ : Ω →ᵇ ℝ) {m : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x)

/-- Averaging in the old time converts to a translate in the new time.
Only the two physical-time intervals of length |t| survive. -/
theorem orbit_average_defect (f : Ω →ᵇ ℝ) (x : Ω) (t R : ℝ) :
    ‖∫ s in 0..R, ρ (φ s x) * (f (changed φ ρ hm hρ t (φ s x)) - f (φ s x))‖ ≤
      2 * ‖f‖ * |t| := by
  let g : ℝ → ℝ := fun u => f (changed φ ρ hm hρ u x)
  have hc : Continuous g :=
    f.continuous.comp
      ((changedFlow φ ρ hm hρ).continuous (continuous_id : Continuous (id : ℝ → ℝ))
        (continuous_const (y := x)))
  let b := clock φ ρ x R
  have hsub :
    (∫ s in 0..R, ρ (φ s x) * (f (changed φ ρ hm hρ t (φ s x)) - f (φ s x))) =
      ∫ u in 0..b, (g (u + t) - g u) := by
    have H :=
      intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R) (f := clock φ ρ x) (f' :=
        fun s => ρ (φ s x)) (g := fun u => g (u + t) - g u)
        (fun s _ => clock_hasDerivAt φ ρ x s)
        (ρ.continuous.comp (φ.continuous continuous_id continuous_const)).continuousOn
        ((hc.comp (continuous_id.add continuous_const)).sub hc)
    simpa only [Function.comp_apply, g, changed_clock, clock_zero, ← changed_shift, mul_comm,
      b] using H
  have hend :
    (∫ u in 0..b, (g (u + t) - g u)) = (∫ u in b..b + t, g u) - (∫ u in 0..t, g u) := by
    have hct : Continuous (fun u : ℝ => g (u + t)) :=
      hc.comp (continuous_id.add continuous_const)
    rw [intervalIntegral.integral_sub (hct.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right, zero_add]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (b + t)),
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b (b + t))]
  have hbnd (a : ℝ) : ‖∫ u in a..a + t, g u‖ ≤ ‖f‖ * |t| := by
    simpa only [add_sub_cancel_left] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + t) (f := g) (C :=
        ‖f‖) fun u _ => f.norm_coe_le_norm _)
  rw [hsub, hend]
  have h₀ := hbnd 0
  rw [zero_add] at h₀
  exact (norm_sub_le _ _).trans (by linarith [hbnd b])

variable [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (hφ : ∀ s, MeasurePreserving (φ s) μ μ)

include hφ in
private theorem stationary_orbit_average (h : Ω →ᵇ ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x, (∫ s in 0..R, h (φ s x)) ∂μ) = R * ∫ x, h x ∂μ := by
  let F : Ω × ℝ → ℝ := fun p => h (φ p.2 p.1)
  have hF : Continuous F := h.continuous.comp (φ.continuous continuous_snd continuous_fst)
  have hi : Integrable F (μ.prod (volume.restrict (Ioc 0 R))) :=
    Integrable.of_bound hF.aestronglyMeasurable ‖h‖
      (ae_of_all _ fun p => h.norm_coe_le_norm _)
  have hf (s : ℝ) : (∫ x, h (φ s x) ∂μ) = ∫ x, h x ∂μ := by
    calc
      _ = ∫ x, h x ∂μ.map (φ s) :=
        (integral_map (hφ s).aemeasurable h.continuous.aestronglyMeasurable).symm
      _ = _ := by rw [(hφ s).map_eq]
  simp_rw [intervalIntegral.integral_of_le hR]
  rw [integral_integral_swap (f := fun x s => h (φ s x)) hi]
  simp_rw [hf]
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const]
  simp

include hφ in
theorem weighted_integral_invariant (f : Ω →ᵇ ℝ) (t : ℝ) :
    (∫ x, ρ x * f (changed φ ρ hm hρ t x) ∂μ) = ∫ x, ρ x * f x ∂μ := by
  let T : C(Ω, Ω) := ⟨changed φ ρ hm hρ t, (changedFlow φ ρ hm hρ).continuous_toFun t⟩
  let u := ρ * f.compContinuous T
  let v := ρ * f
  let h := u - v
  let D := ∫ x, h x ∂μ
  have hav (R : ℝ) (hR : 0 ≤ R) : R * |D| ≤ 2 * ‖f‖ * |t| := by
    have bnd (x : Ω) : ‖∫ s in 0..R, h (φ s x)‖ ≤ 2 * ‖f‖ * |t| := by
      change
        ‖∫ s in 0..R, ρ (φ s x) * f (changed φ ρ hm hρ t (φ s x)) - ρ (φ s x) * f (φ s x)‖ ≤ _
      simpa only [mul_sub] using orbit_average_defect φ ρ hm hρ f x t R
    have H := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ bnd)
    rw [stationary_orbit_average φ μ hφ h hR] at H
    simpa only [D, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR, probReal_univ, mul_one] using
      H
  have hz : D = 0 := by
    by_contra hn
    have hd := abs_pos.mpr hn
    let C := 2 * ‖f‖ * |t|
    have hC : 0 ≤ C := by positivity
    have H := hav ((C + 1) / |D|) (div_nonneg (by positivity) hd.le)
    rw [div_mul_cancel₀ _ hd.ne'] at H
    change C + 1 ≤ C at H
    linarith
  change (∫ x, u x ∂μ) = ∫ x, v x ∂μ
  exact sub_eq_zero.mp ((integral_sub (u.integrable μ) (v.integrable μ)).symm.trans hz)

/-- The probability measure proportional to the density times the original stationary law. -/
def normalizedDensityMeasure : Measure Ω :=
  let ν := μ.withDensity fun x => ENNReal.ofReal (ρ x)
  (ν univ)⁻¹ • ν

omit [SecondCountableTopology Ω] in
include hm hρ in
theorem normalizedDensityMeasure_probability :
    IsProbabilityMeasure (normalizedDensityMeasure ρ μ) := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (ρ x)
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal (ρ.integrable μ).hasFiniteIntegral
  have hmass : ENNReal.ofReal m ≤ ν univ := by
    change _ ≤ (μ.withDensity _) univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ = ∫⁻ _ : Ω, ENNReal.ofReal m ∂μ := by simp
      _ ≤ _ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hρ x)
  have : NeZero (ν univ) := ⟨((ENNReal.ofReal_pos.mpr hm).trans_le hmass).ne'⟩
  change IsProbabilityMeasure ((ν univ)⁻¹ • ν)
  exact ⟨ENNReal.inv_mul_cancel (NeZero.ne (ν univ)) (measure_ne_top _ _)⟩

variable [HasOuterApproxClosed Ω]

include hφ in
/-- Every time of the genuine changed flow preserves the normalized density-weighted law. -/
theorem measurePreserving_changedFlow (t : ℝ) :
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

end C201.AppendixB.SpeedChange
