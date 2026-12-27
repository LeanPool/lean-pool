/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Evolution
import LeanPool.BounceInterface.Interface

/-! # Matching and scattering at one step

The interface event pairs incoming amplitudes before the step with outgoing
amplitudes after the step. Its two pressure and velocity equations determine
the outgoing pair. For one-sided incidence the normalized matching, impedance
and energy laws come from `LeanPool.BounceInterface.Interface`.
-/

namespace LeanPool.CoupledWaveReflection

public section

/-! ## Matching: existence and uniqueness -/
theorem out_pressure_match {zL zR : Rat}
    (h : zL + zR ≠ 0) (a d : Rat) :
    a + outL zL zR a d = outR zL zR a d + d := by
  simp only [outL, outR]; grind

theorem out_velocity_match {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) : (a - outL zL zR a d) / zL
      = (outR zL zR a d - d) / zR := by
  have h1 : zL ≠ 0 := by grind
  have h2 : zR ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  simp only [outL, outR]; grind

/-- Uniqueness of the matching pair: any outgoing pair
matching pressure and velocity equals the interface output. This is the
derivation of the scattering law from the matching conditions.
-/
theorem out_unique {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) {a d b c : Rat}
    (hp : a + b = c + d)
    (hv : (a - b) / zL = (c - d) / zR) :
    b = outL zL zR a d ∧ c = outR zL zR a d := by
  have h1 : zL ≠ 0 := by grind
  have h2 : zR ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  constructor <;> simp only [outL, outR] <;> grind

theorem interface_pressure_after_step {zL zR : Rat}
    (h : zL + zR ≠ 0) (s : WaveState) : s.lr 0 + (step zL zR s).ll 0
      = (step zL zR s).rr 0 + s.rl 0 := by
  rw [step_ll_zero, step_rr_zero]
  exact out_pressure_match h _ _

theorem interface_velocity_after_step {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (s : WaveState) :
    (s.lr 0 - (step zL zR s).ll 0) / zL
      = ((step zL zR s).rr 0 - s.rl 0) / zR := by
  rw [step_ll_zero, step_rr_zero]
  exact out_velocity_match hL hR _ _

/-! ## Derived coefficients and ratios -/

private theorem reflCoeff_eq_reflect (zL zR : Rat) :
    reflCoeff zL zR = BounceInterface.reflect zL zR := by
  simp [reflCoeff, BounceInterface.reflect, BounceInterface.bounce, Rat.add_comm]

private theorem transCoeff_eq_transmit (zL zR : Rat) :
    transCoeff zL zR = BounceInterface.transmit zL zR := by
  simp [transCoeff, BounceInterface.transmit, Rat.add_comm]

private theorem left_incident_coefficients {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) :
    outL zL zR a 0 = reflCoeff zL zR * a ∧
      outR zL zR a 0 = transCoeff zL zR * a := by
  have hsum : zL + zR ≠ 0 := by grind
  have hmatching : BounceInterface.Matching zL zR (outL zL zR 1 0) (outR zL zR 1 0) :=
    ⟨by simpa only [Rat.add_zero] using out_pressure_match hsum 1 0,
      by simpa only [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
        using out_velocity_match hL hR 1 0⟩
  obtain ⟨reflected, transmitted⟩ := BounceInterface.matching_unique zL zR
    (by grind) (by grind) (by grind) _ _ hmatching
  rw [← reflCoeff_eq_reflect] at reflected
  rw [← transCoeff_eq_transmit] at transmitted
  constructor
  · simpa [reflected, Rat.mul_comm] using outL_scale hsum a 1 0
  · simpa [transmitted, Rat.mul_comm] using outR_scale hsum a 1 0

private theorem right_incident_coefficients {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (d : Rat) :
    outR zL zR 0 d = reflCoeffR zL zR * d ∧
      outL zL zR 0 d = transCoeffR zL zR * d := by
  obtain ⟨reflected, transmitted⟩ := left_incident_coefficients hR hL d
  constructor
  · simpa [outL, outR, reflCoeff, reflCoeffR, Rat.add_comm] using reflected
  · simpa [outL, outR, transCoeff, transCoeffR, Rat.add_comm] using transmitted

/-! ## No reflection iff matched; sign regimes -/

theorem reflCoeff_eq_zero_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflCoeff zL zR = 0 ↔ zL = zR := by
  rw [reflCoeff_eq_reflect]
  exact BounceInterface.reflect_eq_zero_iff zL zR hL hR

theorem transCoeff_eq_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : transCoeff zL zR = 1 ↔ zL = zR := by
  have h3 : zL + zR ≠ 0 := by grind
  simp only [transCoeff]
  constructor <;> intro h <;> grind

theorem outL_eq_zero_of_matched {z : Rat}
    (hz : 0 < z) (a : Rat) : outL z z a 0 = 0 ∧ outR z z a 0 = a := by
  obtain ⟨reflected, transmitted⟩ := left_incident_coefficients hz hz a
  rw [reflCoeff_eq_reflect, BounceInterface.reflect_self, Rat.zero_mul] at reflected
  rw [transCoeff_eq_transmit, BounceInterface.transmit_self z (by grind),
    Rat.one_mul] at transmitted
  exact ⟨reflected, transmitted⟩

theorem reflCoeff_pos_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : 0 < reflCoeff zL zR ↔ zL < zR := by
  rw [reflCoeff_eq_reflect]
  exact BounceInterface.reflect_pos_iff zL zR hL hR

theorem reflCoeff_neg_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflCoeff zL zR < 0 ↔ zR < zL := by
  rw [reflCoeff_eq_reflect]
  exact BounceInterface.reflect_neg_iff zL zR hL hR

theorem reflCoeff_abs_bounds {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    -1 < reflCoeff zL zR ∧ reflCoeff zL zR < 1 := by
  rw [reflCoeff_eq_reflect]
  exact BounceInterface.reflect_mem zL zR hL hR

theorem transCoeff_bounds {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    0 < transCoeff zL zR ∧ transCoeff zL zR < 2 := by
  rw [transCoeff_eq_transmit]
  exact ⟨BounceInterface.transmit_pos zL zR hL hR,
    BounceInterface.transmit_lt_two zL zR hL hR⟩

theorem transCoeff_gt_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : 1 < transCoeff zL zR ↔ zL < zR := by
  have hsum : 0 < zL + zR := by grind
  simp only [transCoeff]
  rw [Rat.lt_div_iff hsum]
  constructor <;> intro h <;> grind

theorem transCoeff_lt_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : transCoeff zL zR < 1 ↔ zR < zL := by
  have hsum : 0 < zL + zR := by grind
  simp only [transCoeff]
  rw [Rat.div_lt_iff hsum]
  constructor <;> intro h <;> grind

/-- The reflection coefficient is strictly increasing in the
right impedance at fixed left impedance.
-/
theorem reflCoeff_strictMono_right {zL y1 y2 : Rat}
    (hL : 0 < zL) (hy1 : 0 < y1) (h : y1 < y2) :
    reflCoeff zL y1 < reflCoeff zL y2 := by
  have hy2 : 0 < y2 := by grind
  have hdiff : reflCoeff zL y2 - reflCoeff zL y1
      = 2 * zL * (y2 - y1) / ((zL + y1) * (zL + y2)) := by
    have h1 : zL + y1 ≠ 0 := by grind
    have h2 : zL + y2 ≠ 0 := by grind
    simp only [reflCoeff]; grind
  have hpos : 0 < 2 * zL * (y2 - y1) / ((zL + y1) * (zL + y2)) := by
    apply div_pos_of_pos_of_pos
    · grind [Rat.mul_pos hL (show (0:Rat) < y2 - y1 by grind)]
    · exact Rat.mul_pos (by grind) (by grind)
  grind

/-! ## Energy fractions partition the incident flux -/
private theorem reflFrac_eq_reflectedEnergy (zL zR : Rat) :
    reflFrac zL zR = BounceInterface.reflectedEnergy zL zR := by
  simp [reflFrac, BounceInterface.reflectedEnergy, reflCoeff_eq_reflect, Rat.pow_succ]

private theorem transFrac_eq_transmittedEnergy (zL zR : Rat) :
    transFrac zL zR = BounceInterface.transmittedEnergy zL zR := by
  rw [BounceInterface.transmittedEnergy_eq]
  simp [transFrac, Rat.pow_succ, Rat.add_comm]

theorem reflFrac_add_transFrac {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflFrac zL zR + transFrac zL zR = 1 := by
  rw [reflFrac_eq_reflectedEnergy, transFrac_eq_transmittedEnergy]
  exact BounceInterface.energy_conservation zL zR (by grind) (by grind)

theorem reflFrac_nonneg (zL zR : Rat) : 0 ≤ reflFrac zL zR := sq_nonneg _

theorem transFrac_pos {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : 0 < transFrac zL zR := by
  simp only [transFrac]
  apply div_pos_of_pos_of_pos
  · have := Rat.mul_pos hL hR; grind
  · exact Rat.mul_pos (by grind) (by grind)

theorem transFrac_le_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : transFrac zL zR ≤ 1 := by
  have h := reflFrac_add_transFrac hL hR
  have h2 := reflFrac_nonneg zL zR
  grind

theorem reflFrac_lt_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflFrac zL zR < 1 := by
  have h := reflFrac_add_transFrac hL hR
  have h2 := transFrac_pos hL hR
  grind

theorem transFrac_eq_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : transFrac zL zR = 1 ↔ zL = zR := by
  have h := reflFrac_add_transFrac hL hR
  constructor
  · intro h1
    have hr : reflFrac zL zR = 0 := by grind
    have hc : reflCoeff zL zR = 0 := sq_eq_zero hr
    exact (reflCoeff_eq_zero_iff hL hR).mp hc
  · intro h1
    have hc : reflCoeff zL zR = 0 := (reflCoeff_eq_zero_iff hL hR).mpr h1
    have hr : reflFrac zL zR = 0 := by
      simp [reflFrac, hc]
    grind

/-- One-sided flux partition obtained from the normalized energy fractions. -/
theorem flux_partition {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) :
    outL zL zR a 0 * outL zL zR a 0 / zL
      + outR zL zR a 0 * outR zL zR a 0 / zR = a * a / zL := by
  obtain ⟨reflected, transmitted⟩ := left_incident_coefficients hL hR a
  rw [reflected, transmitted]
  have hsum := reflFrac_add_transFrac hL hR
  rw [reflFrac_eq_reflectedEnergy, transFrac_eq_transmittedEnergy] at hsum
  rw [reflCoeff_eq_reflect, transCoeff_eq_transmit]
  have scaled := congrArg (fun fraction : Rat => fraction * (a * a / zL)) hsum
  simp only [BounceInterface.reflectedEnergy, BounceInterface.transmittedEnergy,
    Rat.pow_succ] at scaled
  have hnonzero : zL ≠ 0 := by grind
  grind

theorem reflected_flux_le_incident {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) :
    outL zL zR a 0 * outL zL zR a 0 / zL ≤ a * a / zL := by
  have h := flux_partition hL hR a
  have h2 : 0 ≤ outR zL zR a 0 * outR zL zR a 0 / zR :=
    div_nonneg_of_nonneg_of_pos (sq_nonneg _) hR
  grind

theorem transmitted_flux_le_incident {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) :
    outR zL zR a 0 * outR zL zR a 0 / zR ≤ a * a / zL := by
  have h := flux_partition hL hR a
  have h2 : 0 ≤ outL zL zR a 0 * outL zL zR a 0 / zL :=
    div_nonneg_of_nonneg_of_pos (sq_nonneg _) hL
  grind

/-! ## Total-reflection limits, quantitative
Rigid limit `zR` large: reflection tends to `+1` and the transmitted energy
fraction to `0`, although the transmitted pressure amplitude tends to twice
the incident. Pressure- release limit `zR` small: reflection tends to `-1` and
the transmitted amplitude to `0`. Both are stated with explicit thresholds, no
topology.
-/

theorem one_sub_reflCoeff_eq {zL zR : Rat}
    (h : zL + zR ≠ 0) : 1 - reflCoeff zL zR = 2 * zL / (zL + zR) := by
  simp only [reflCoeff]; grind

theorem one_add_reflCoeff_eq {zL zR : Rat}
    (h : zL + zR ≠ 0) : 1 + reflCoeff zL zR = 2 * zR / (zL + zR) := by
  simp only [reflCoeff]; grind

theorem rigid_limit {zL : Rat} (hL : 0 < zL)
    {eps : Rat} (heps : 0 < eps) : ∃ T : Nat, ∀ zR : Rat, T < zR →
      1 - eps < reflCoeff zL zR ∧ reflCoeff zL zR < 1
        ∧ transFrac zL zR < eps := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((2 * zL + 4 * zL) / eps)
  refine ⟨T, fun zR hzR => ?_⟩
  have hR : 0 < zR := by
    have hTn := nat_cast_nonneg T; grind
  have hsum : 0 < zL + zR := by grind
  have hbig : (2 * zL + 4 * zL) / eps < zR := by grind
  have h1 : 2 * zL / (zL + zR) < eps := by
    rw [Rat.div_lt_iff hsum]
    rw [Rat.div_lt_iff heps] at hbig
    have hprod := Rat.mul_pos hL heps
    grind
  have h2 : transFrac zL zR < eps := by
    simp only [transFrac]
    rw [Rat.div_lt_iff (Rat.mul_pos hsum hsum)]
    rw [Rat.div_lt_iff heps] at hbig
    have hprod : 0 < (eps * zR - (2 * zL + 4 * zL)) * (zL + zR) :=
      Rat.mul_pos (by grind) hsum
    have hprod2 := Rat.mul_pos hL hR
    have hid : eps * ((zL + zR) * (zL + zR))
        = eps * zR * (zL + zR) + eps * zL * (zL + zR) := by
      grind
    have hpos2 : 0 < eps * zL * (zL + zR) :=
      Rat.mul_pos (Rat.mul_pos heps hL) hsum
    have hsq := sq_nonneg zL
    grind
  refine ⟨?_, (reflCoeff_abs_bounds hL hR).2, h2⟩
  have h4 := one_sub_reflCoeff_eq (zL := zL) (zR := zR)
    (by grind)
  grind

theorem pressure_release_limit {zL : Rat} (hL : 0 < zL)
    {eps : Rat} (heps : 0 < eps) : ∃ delta : Rat, 0 < delta ∧ ∀ zR : Rat,
      0 < zR → zR < delta → reflCoeff zL zR < -1 + eps ∧ -1 < reflCoeff zL zR
          ∧ transCoeff zL zR < eps := by
  refine ⟨eps * zL / 2, by
    have := Rat.mul_pos heps hL; grind, fun zR hR hzR => ?_⟩
  have hsum : 0 < zL + zR := by grind
  have h1 : 2 * zR / (zL + zR) < eps := by
    rw [Rat.div_lt_iff hsum]
    have hprod := Rat.mul_pos heps hR
    grind
  have h4 := one_add_reflCoeff_eq (zL := zL) (zR := zR)
    (by grind)
  refine ⟨by grind, (reflCoeff_abs_bounds hL hR).1, ?_⟩
  simp only [transCoeff]
  exact h1

/-! ## Identifiability of the impedance ratio -/
theorem reflCoeff_of_ratio {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflCoeff zL zR
      = (zR / zL - 1) / (zR / zL + 1) := by
  have h1 : zL ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  have h4 : zR / zL + 1 ≠ 0 := by
    have hpos : 0 < zR / zL := div_pos_of_pos_of_pos hR hL
    grind
  simp only [reflCoeff]; grind

theorem ratio_of_reflCoeff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : zR / zL
      = (1 + reflCoeff zL zR) / (1 - reflCoeff zL zR) := by
  have h1 : zL ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  have hlt := (reflCoeff_abs_bounds hL hR).2
  have h4 : 1 - reflCoeff zL zR ≠ 0 := by grind
  simp only [reflCoeff]; grind

theorem transCoeff_of_ratio {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR = 2 * (zR / zL) / (zR / zL + 1) := by
  have h1 : zL ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  have h4 : zR / zL + 1 ≠ 0 := by
    have hpos : 0 < zR / zL := div_pos_of_pos_of_pos hR hL
    grind
  simp only [transCoeff]; grind

/-- Same reflection coefficient at the same left impedance
forces the same right impedance: the coefficient cannot be matched by
retuning.
-/
theorem reflCoeff_injective_right {zL y1 y2 : Rat}
    (hL : 0 < zL) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (h : reflCoeff zL y1 = reflCoeff zL y2) : y1 = y2 := by
  by_cases hlt : y1 < y2
  · have := reflCoeff_strictMono_right hL hy1 hlt
    grind
  · by_cases hgt : y2 < y1
    · have := reflCoeff_strictMono_right hL hy2 hgt
      grind
    · grind

/-! ## Main declarations: interface -/
/-- At the scattering event, pre-step incoming and post-step outgoing
amplitudes match pressure and velocity. The outgoing pair is unique. -/
theorem interface_continuity_unique :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d : Rat) (s : WaveState), a + outL zL zR a d = outR zL zR a d + d
        ∧ (a - outL zL zR a d) / zL = (outR zL zR a d - d) / zR
        ∧ (∀ b c : Rat, a + b = c + d → (a - b) / zL = (c - d) / zR
            → b = outL zL zR a d ∧ c = outR zL zR a d)
        ∧ s.lr 0 + (step zL zR s).ll 0 = (step zL zR s).rr 0 + s.rl 0
        ∧ (s.lr 0 - (step zL zR s).ll 0) / zL
            = ((step zL zR s).rr 0 - s.rl 0) / zR := by
  intro zL zR hL hR a d s
  have h : zL + zR ≠ 0 := by grind
  exact ⟨out_pressure_match h a d, out_velocity_match hL hR a d,
    fun b c hp hv => out_unique hL hR hp hv,
    interface_pressure_after_step h s, interface_velocity_after_step hL hR s⟩

/-- Main: reflection and transmission coefficients derived
from the matching law, as ratios of attained outgoing to incident amplitudes,
-/
theorem reflection_transmission_derived :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d : Rat), outL zL zR a 0 = reflCoeff zL zR * a
        ∧ outR zL zR a 0 = transCoeff zL zR * a
        ∧ outR zL zR 0 d = reflCoeffR zL zR * d
        ∧ outL zL zR 0 d = transCoeffR zL zR * d ∧ outL zL zR a d
            = reflCoeff zL zR * a + transCoeffR zL zR * d ∧ outR zL zR a d
            = transCoeff zL zR * a + reflCoeffR zL zR * d
        ∧ transCoeff zL zR = 1 + reflCoeff zL zR
        ∧ reflCoeffR zL zR = -reflCoeff zL zR := by
  intro zL zR hL hR a d
  have h : zL + zR ≠ 0 := by grind
  obtain ⟨leftReflection, leftTransmission⟩ := left_incident_coefficients hL hR a
  obtain ⟨rightReflection, rightTransmission⟩ := right_incident_coefficients hL hR d
  exact ⟨leftReflection, leftTransmission, rightReflection, rightTransmission,
    outL_decompose h a d, outR_decompose h a d, transCoeff_add_reflCoeff h, reflCoeffR_eq_neg h⟩

/-- Main: energy flux through the interface is conserved:
net flux lost by the left medium equals net flux gained by the right, outgoing
-/
theorem energy_flux_interface : ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d : Rat), (a * a - outL zL zR a d * outL zL zR a d) / zL
          = (outR zL zR a d * outR zL zR a d - d * d) / zR
        ∧ outL zL zR a d * outL zL zR a d / zL
            + outR zL zR a d * outR zL zR a d / zR = a * a / zL + d * d / zR
        ∧ outL zL zR a 0 * outL zL zR a 0 / zL
            + outR zL zR a 0 * outR zL zR a 0 / zR = a * a / zL
        ∧ outL zL zR a 0 * outL zL zR a 0 / zL ≤ a * a / zL
        ∧ outR zL zR a 0 * outR zL zR a 0 / zR ≤ a * a / zL := by
  intro zL zR hL hR a d
  exact ⟨scattering_flux hL hR a d, scattering_energy hL hR a d,
    flux_partition hL hR a, reflected_flux_le_incident hL hR a,
    transmitted_flux_le_incident hL hR a⟩

/-- For nonzero one-sided incidence, the reflected amplitude is zero exactly
when the impedances match. Then the transmitted amplitude is the incident one. -/
theorem no_reflection_iff_matched :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a : Rat), (reflCoeff zL zR = 0 ↔ zL = zR)
        ∧ (transCoeff zL zR = 1 ↔ zL = zR)
        ∧ (outL zL zR a 0 = 0 ∧ a ≠ 0 → zL = zR)
        ∧ (zL = zR → outL zL zR a 0 = 0 ∧ outR zL zR a 0 = a) := by
  intro zL zR hL hR a
  have h : zL + zR ≠ 0 := by grind
  refine ⟨reflCoeff_eq_zero_iff hL hR,
    transCoeff_eq_one_iff hL hR, fun ⟨h0, ha⟩ => ?_, fun heq => ?_⟩
  · rw [outL_one_sided h] at h0
    have hc : reflCoeff zL zR = 0 := by
      cases Rat.mul_eq_zero.mp h0 with
      | inl h1 => exact h1
      | inr h1 => exact absurd h1 ha
    exact (reflCoeff_eq_zero_iff hL hR).mp hc
  · subst heq
    exact outL_eq_zero_of_matched hL a

/-- The reflection sign follows the impedance difference. The coefficients
also satisfy sharp interval bounds and right-impedance monotonicity. -/
theorem sign_regimes : ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR),
      (0 < reflCoeff zL zR ↔ zL < zR) ∧ (reflCoeff zL zR < 0 ↔ zR < zL)
        ∧ -1 < reflCoeff zL zR ∧ reflCoeff zL zR < 1
        ∧ 0 < transCoeff zL zR ∧ transCoeff zL zR < 2
        ∧ (1 < transCoeff zL zR ↔ zL < zR) ∧ (transCoeff zL zR < 1 ↔ zR < zL)
        ∧ (∀ y : Rat, zR < y → reflCoeff zL zR < reflCoeff zL y) := by
  intro zL zR hL hR
  obtain ⟨hb1, hb2⟩ := reflCoeff_abs_bounds hL hR
  obtain ⟨ht1, ht2⟩ := transCoeff_bounds hL hR
  exact ⟨reflCoeff_pos_iff hL hR, reflCoeff_neg_iff hL hR,
    hb1, hb2, ht1, ht2, transCoeff_gt_one_iff hL hR,
    transCoeff_lt_one_iff hL hR,
    fun y hy => reflCoeff_strictMono_right hL hR hy⟩

/-- Main: reflected and transmitted energy fractions
partition the incident flux, each in range, with full transmission exactly at
-/
theorem energy_fractions_partition :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR),
      reflFrac zL zR + transFrac zL zR = 1
        ∧ 0 ≤ reflFrac zL zR ∧ reflFrac zL zR < 1
        ∧ 0 < transFrac zL zR ∧ transFrac zL zR ≤ 1
        ∧ (transFrac zL zR = 1 ↔ zL = zR) := by
  intro zL zR hL hR
  exact ⟨reflFrac_add_transFrac hL hR,
    reflFrac_nonneg zL zR, reflFrac_lt_one hL hR,
    transFrac_pos hL hR, transFrac_le_one hL hR, transFrac_eq_one_iff hL hR⟩

/-- Main: total-reflection limits with explicit thresholds.
Rigid right medium: reflection above `1 - eps` and transmitted fraction below
-/
theorem total_reflection_limits : ∀ {zL : Rat} (_hL : 0 < zL) {eps : Rat}
      (_heps : 0 < eps), (∃ T : Nat, ∀ zR : Rat, T < zR →
        1 - eps < reflCoeff zL zR ∧ reflCoeff zL zR < 1
          ∧ transFrac zL zR < eps) ∧ (∃ delta : Rat, 0 < delta ∧ ∀ zR : Rat,
            0 < zR → zR < delta → reflCoeff zL zR < -1 + eps
                ∧ -1 < reflCoeff zL zR ∧ transCoeff zL zR < eps) := by
  intro zL hL eps heps
  exact ⟨rigid_limit hL heps, pressure_release_limit hL heps⟩

/-- Main: identifiability. The reflection coefficient is a
function of the impedance ratio alone, the ratio is recovered from the
-/
theorem identifiability_ratio : ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR),
      reflCoeff zL zR = (zR / zL - 1) / (zR / zL + 1) ∧ zR / zL
            = (1 + reflCoeff zL zR) / (1 - reflCoeff zL zR) ∧ transCoeff zL zR
            = 2 * (zR / zL) / (zR / zL + 1) ∧ (∀ y : Rat, 0 < y
            → reflCoeff zL y = reflCoeff zL zR → y = zR) := by
  intro zL zR hL hR
  exact ⟨reflCoeff_of_ratio hL hR, ratio_of_reflCoeff hL hR,
    transCoeff_of_ratio hL hR,
    fun y hy h => reflCoeff_injective_right hL hy hR h⟩

end

end LeanPool.CoupledWaveReflection
