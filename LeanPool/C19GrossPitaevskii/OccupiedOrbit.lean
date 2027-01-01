/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.CriticalBackground
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Uniform live histories parameterized by their matter density -/

@[expose] public section
namespace C19GrossPitaevskii

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Complex Filter LeanDirac Set
open scoped Topology
noncomputable section

/-- Positive coefficient of the fifth-power bare balance on the occupied branch. -/
def wellWeight : ℝ := 3 / 19^8

theorem well_weight_pos : 0 < wellWeight := by norm_num [wellWeight]

theorem occupation_from_well (b : ℝ) :
    occupation b = wellWeight * (361 - b)^5 := by
  unfold occupation calibrationWell wellWeight
  ring

/-- Regulator density selected by the homogeneous zero-force condition. -/
def balancedChi (n : ℝ) : ℝ := 361 - (n / wellWeight)^((1 : ℝ) / 5)

theorem root_fifth_power {x : ℝ} (hx : 0 ≤ x) :
    (x^((1 : ℝ) / 5))^5 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem fifth_power_root {x : ℝ} (hx : 0 ≤ x) :
    (x^5)^((1 : ℝ) / 5) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem balanced_chi_recovers_matter {n : ℝ} (hn : 0 ≤ n) :
    occupation (balancedChi n) = n := by
  rw [occupation_from_well]
  unfold balancedChi
  rw [sub_sub_cancel, root_fifth_power (div_nonneg hn well_weight_pos.le)]
  field_simp [well_weight_pos.ne']

theorem matter_recovers_balanced_chi {b : ℝ} (hb : b ≤ 361) :
    balancedChi (occupation b) = b := by
  unfold balancedChi
  rw [occupation_from_well, mul_div_cancel_left₀ _ well_weight_pos.ne',
    fifth_power_root (sub_nonneg.mpr hb), sub_sub_cancel]

theorem balanced_chi_continuous : Continuous balancedChi := by
  unfold balancedChi
  exact continuous_const.sub
    ((continuous_id.div_const wellWeight).rpow_const (fun _ => Or.inr (by norm_num)))

theorem well_slope_pos {b : ℝ} (hb : b < 361) : 0 < wellSlope b := by
  unfold wellSlope
  have h : b - (19 : ℝ)^2 ≠ 0 := by norm_num; linarith
  have hp : 0 < (b - (19 : ℝ)^2)^4 := by
    rw [show (b - (19 : ℝ)^2)^4 = ((b - (19 : ℝ)^2)^2)^2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 h)
  exact div_pos (mul_pos (by norm_num) hp) (by norm_num)

theorem occupation_derivative (b : ℝ) :
    HasDerivAt occupation (-wellSlope b) b := by
  have h := (((hasDerivAt_id b).sub_const ((19 : ℝ)^2)).pow 5).const_mul
    (3 / (19 : ℝ)^8)
  have h' := h.neg
  convert h' using 1
  · ext y
    simp [occupation, calibrationWell, div_eq_mul_inv]
    ring
  · simp only [wellSlope, id_eq]
    ring

theorem balanced_chi_derivative {b : ℝ} (hb : b < 361) :
    HasDerivAt balancedChi (-(wellSlope b)⁻¹) (occupation b) := by
  have hw := well_slope_pos hb
  have hi : ∀ᶠ n in 𝓝 (occupation b), occupation (balancedChi n) = n := by
    filter_upwards [lt_mem_nhds (occupation_pos hb)] with n hn
    exact balanced_chi_recovers_matter hn.le
  -- The starting derivative and inverse both live at the same occupied preparation.
  have hd' : HasDerivAt occupation (-wellSlope b) (balancedChi (occupation b)) := by
    rw [matter_recovers_balanced_chi hb.le]
    exact occupation_derivative b
  simpa only [inv_neg] using
    hd'.of_local_left_inverse balanced_chi_continuous.continuousAt (neg_ne_zero.mpr hw.ne') hi

theorem rest_rate_continuous : Continuous restRate := by
  have hd : Differentiable ℝ occupation := fun b => (occupation_derivative b).differentiableAt
  exact hd.continuous.add continuous_id

theorem background_open_at_density {b : ℝ} (hb : Background b) (hr : restRate b < 361) :
    ∀ᶠ n in 𝓝 (occupation b), Background (balancedChi n) := by
  have hn := balanced_chi_continuous.continuousAt (x := occupation b)
  have hnb : Tendsto balancedChi (𝓝 (occupation b)) (𝓝 b) := by
    simpa only [matter_recovers_balanced_chi hb.belowVacuum.le] using hn.tendsto
  have hrate := rest_rate_continuous.continuousAt.tendsto.comp hnb
  filter_upwards [hnb.eventually (lt_mem_nhds hb.positive),
    hnb.eventually (gt_mem_nhds hb.belowVacuum), hrate.eventually (gt_mem_nhds hr)]
    with n hp hv hh
  exact ⟨hp, hv, hh.le⟩

theorem critical_carrier_interior : restRate (criticalDensity 0) < 361 := by
  rw [critical_rate]
  linarith [critical_distance_positive]

theorem exact_live_occupied_neighborhood {Site : Type} [Fintype Site]
    (g : C19Lattice Site) {b : ℝ} (hb : Background b) (hr : restRate b < 361) :
    ∀ᶠ n in 𝓝 (occupation b), occupation (balancedChi n) = n ∧
      ∀ m, LeanGauge.advance timeStep (c19Bond g) (history (balancedChi n) m)
        (history (balancedChi n) (m + 1)) = history (balancedChi n) (m + 2) := by
  filter_upwards [background_open_at_density hb hr, lt_mem_nhds (occupation_pos hb.belowVacuum)]
    with n hn hp
  exact ⟨balanced_chi_recovers_matter hp.le, fun m => exact_history g hn m⟩

/-- Principal angular frequency read from the centered phase of the exact orbit. -/
def orbitFrequency (b : ℝ) : ℝ := Real.arccos (carrierCos b) / timeStep

/-- Angular frequency as a function of the actual matter density. -/
def densityFrequency (n : ℝ) : ℝ := orbitFrequency (balancedChi n)

theorem tick_pos : 0 < timeStep := by norm_num [timeStep]

theorem carrier_cos_interior {b : ℝ} (hb : Background b) :
    -1 < carrierCos b ∧ carrierCos b < 1 := by
  have hlo : 1 / 2 ≤ carrierCos b := carrier_real hb
  have hhi := background_rate_pos hb
  constructor
  · linarith
  · unfold carrierCos timeStep
    linarith

theorem orbit_phase_exact {b : ℝ} (hb : Background b) :
    timeStep * orbitFrequency b ∈ Ioo 0 Real.pi ∧
      Real.cos (timeStep * orbitFrequency b) = (carrier b).re := by
  have he : timeStep * orbitFrequency b = Real.arccos (carrierCos b) := by
    unfold orbitFrequency
    field_simp [tick_pos.ne']
  have hc := carrier_cos_interior hb
  rw [he, carrier_re]
  exact ⟨⟨Real.arccos_pos.mpr hc.2, Real.arccos_lt_pi.mpr hc.1⟩,
    Real.cos_arccos hc.1.le hc.2.le⟩

theorem carrier_sine_square (b : ℝ) : 1 - carrierCos b ^ 2 = carrierSinSq b := by
  unfold carrierCos carrierSinSq centeredPhaseRateSq
  ring

theorem carrier_sine_sq_pos {b : ℝ} (hb : Background b) : 0 < carrierSinSq b := by
  rw [← carrier_sine_square]
  have h := carrier_cos_interior hb
  nlinarith [mul_pos (show 0 < 1 - carrierCos b by linarith [h.2])
    (show 0 < 1 + carrierCos b by linarith [h.1])]

/-- First-order time weight read from the occupied orbit's measured step phase. -/
def phaseTimeWeight (b : ℝ) : ℝ := 2 * Real.sqrt (carrierSinSq b) / timeStep

theorem phase_time_weight_pos {b : ℝ} (hb : Background b) : 0 < phaseTimeWeight b := by
  unfold phaseTimeWeight
  positivity [carrier_sine_sq_pos hb, tick_pos]

theorem phase_time_weight_sq {b : ℝ} (hb : Background b) :
    phaseTimeWeight b ^ 2 = carrierSinSq b * timeFactor := by
  unfold phaseTimeWeight timeFactor
  rw [div_pow, mul_pow, Real.sq_sqrt (carrier_sine_sq_pos hb).le]
  ring

end
end C19GrossPitaevskii
