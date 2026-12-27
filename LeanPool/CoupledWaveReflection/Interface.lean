/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Evolution

/-! # The interface law and the attained BounceInterface coefficients
Outgoing amplitudes are the unique pair matching pressure and
velocity across the interface. The one-sided coefficients are
BounceInterface's `reflect` and `transmit`, imported in Basic; the
no-reflection, sign, bound, energy-fraction, and ratio facts below
are derived from BounceInterface theorems applied to the attained
outgoing amplitudes, not re-proved as new algebra. The quantitative
total-reflection limits are threshold statements at positive
impedances only. Candidate model only; impedances are declared.
Kai wrote most Lean proofs. Joe Bolle led the research, design, and review. -/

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
/-! ## No reflection iff matched; sign regimes -/
theorem reflCoeff_eq_zero_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflCoeff zL zR = 0 ↔ zL = zR :=
  LeanPool.BounceInterface.reflect_eq_zero_iff zL zR hL hR

theorem transCoeff_eq_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : transCoeff zL zR = 1 ↔ zL = zR := by
  constructor
  · intro h
    have h2 := transCoeff_add_reflCoeff (zL := zL) (zR := zR) (by grind)
    have hc : reflCoeff zL zR = 0 := by grind
    exact (reflCoeff_eq_zero_iff hL hR).mp hc
  · intro h
    subst h
    exact LeanPool.BounceInterface.transmit_self zL (by grind)

theorem outL_eq_zero_of_matched {z : Rat}
    (hz : 0 < z) (a : Rat) : outL z z a 0 = 0 ∧ outR z z a 0 = a := by
  have h : z + z ≠ 0 := by grind
  rw [outL_one_sided h, outR_one_sided h]
  have hr : reflCoeff z z = 0 :=
    LeanPool.BounceInterface.reflect_self z
  have ht : transCoeff z z = 1 :=
    LeanPool.BounceInterface.transmit_self z (by grind)
  rw [hr, ht]
  constructor <;> grind

theorem reflCoeff_pos_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : 0 < reflCoeff zL zR ↔ zL < zR :=
  LeanPool.BounceInterface.reflect_pos_iff zL zR hL hR

theorem reflCoeff_neg_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflCoeff zL zR < 0 ↔ zR < zL :=
  LeanPool.BounceInterface.reflect_neg_iff zL zR hL hR

theorem reflCoeff_abs_bounds {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    -1 < reflCoeff zL zR ∧ reflCoeff zL zR < 1 :=
  LeanPool.BounceInterface.reflect_mem zL zR hL hR

theorem transCoeff_bounds {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    0 < transCoeff zL zR ∧ transCoeff zL zR < 2 :=
  ⟨LeanPool.BounceInterface.transmit_pos zL zR hL hR,
    LeanPool.BounceInterface.transmit_lt_two zL zR hL hR⟩

theorem transCoeff_gt_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : 1 < transCoeff zL zR ↔ zL < zR := by
  have h2 := transCoeff_add_reflCoeff (zL := zL) (zR := zR) (by grind)
  constructor
  · intro h
    exact (reflCoeff_pos_iff hL hR).mp (by grind)
  · intro h
    have := (reflCoeff_pos_iff hL hR).mpr h
    grind

theorem transCoeff_lt_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : transCoeff zL zR < 1 ↔ zR < zL := by
  have h2 := transCoeff_add_reflCoeff (zL := zL) (zR := zR) (by grind)
  constructor
  · intro h
    exact (reflCoeff_neg_iff hL hR).mp (by grind)
  · intro h
    have := (reflCoeff_neg_iff hL hR).mpr h
    grind

/-- The reflection coefficient is strictly increasing in the
right impedance at fixed left impedance. Derived from
BounceInterface's `rFromZRatio_mono` through
`bounce_eq_rFromZRatio`, not re-proved.
-/
theorem reflCoeff_strictMono_right {zL y1 y2 : Rat}
    (hL : 0 < zL) (hy1 : 0 < y1) (h : y1 < y2) :
    reflCoeff zL y1 < reflCoeff zL y2 := by
  have hy2 : 0 < y2 := by grind
  have key : ∀ y : Rat, reflCoeff zL y
      = LeanPool.BounceInterface.rFromZRatio (y / zL) := by
    intro y
    unfold reflCoeff
    rw [LeanPool.BounceInterface.reflect_eq_bounce,
      LeanPool.BounceInterface.bounce_eq_rFromZRatio y zL (by grind)]
  rw [key y1, key y2]
  apply LeanPool.BounceInterface.rFromZRatio_mono
  · exact div_pos_of_pos_of_pos hy1 hL
  · rw [Rat.div_lt_iff hL]
    have hmul := Rat.mul_lt_mul_of_pos_right h hL
    grind

/-! ## Energy fractions partition the incident flux -/
theorem reflFrac_add_transFrac {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflFrac zL zR + transFrac zL zR = 1 :=
  LeanPool.BounceInterface.energy_conservation zL zR (by grind) (by grind)

theorem reflFrac_nonneg (zL zR : Rat) : 0 ≤ reflFrac zL zR :=
  LeanPool.BounceInterface.reflectedEnergy_nonneg zL zR

theorem transFrac_pos {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : 0 < transFrac zL zR :=
  LeanPool.BounceInterface.transmittedEnergy_pos zL zR hL hR

theorem transFrac_le_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : transFrac zL zR ≤ 1 := by
  have h := reflFrac_add_transFrac hL hR
  have h2 := reflFrac_nonneg zL zR
  grind

theorem reflFrac_lt_one {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : reflFrac zL zR < 1 :=
  LeanPool.BounceInterface.reflectedEnergy_lt_one zL zR hL hR

theorem transFrac_eq_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : transFrac zL zR = 1 ↔ zL = zR := by
  have h := reflFrac_add_transFrac hL hR
  constructor
  · intro h1
    have hr : reflFrac zL zR = 0 := by grind
    have hc : reflCoeff zL zR = 0 := by
      have hr2 : reflCoeff zL zR * reflCoeff zL zR = 0 := by
        have hsq : reflFrac zL zR
            = reflCoeff zL zR * reflCoeff zL zR := by
          simp only [reflFrac, reflCoeff,
            LeanPool.BounceInterface.reflectedEnergy]
          grind
        rw [hsq] at hr
        exact hr
      exact sq_eq_zero hr2
    exact (reflCoeff_eq_zero_iff hL hR).mp hc
  · intro h1
    have hc : reflCoeff zL zR = 0 := (reflCoeff_eq_zero_iff hL hR).mpr h1
    have hr : reflFrac zL zR = 0 := by
      have hsq : reflFrac zL zR
          = reflCoeff zL zR * reflCoeff zL zR := by
        simp only [reflFrac, reflCoeff,
          LeanPool.BounceInterface.reflectedEnergy]
        grind
      rw [hsq, hc]
      grind
    grind

/-- Flux form of the partition: for one-sided incidence of
amplitude `a`, reflected flux plus transmitted flux equals incident flux, each
term signed as a square over impedance.
-/
theorem flux_partition {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a : Rat) : outL zL zR a 0 * outL zL zR a 0 / zL
        + outR zL zR a 0 * outR zL zR a 0 / zR = a * a / zL := by
  have h := scattering_energy hL hR a 0
  simp at h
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
  have hswap := LeanPool.BounceInterface.transmit_add_transmit_swap
    zL zR (by grind)
  have hone := transCoeff_add_reflCoeff (zL := zL) (zR := zR) h
  simp only [transCoeff, LeanPool.BounceInterface.transmit] at hswap hone
  grind

theorem one_add_reflCoeff_eq {zL zR : Rat}
    (h : zL + zR ≠ 0) : 1 + reflCoeff zL zR = 2 * zR / (zL + zR) := by
  have hone := transCoeff_add_reflCoeff (zL := zL) (zR := zR) h
  simp only [transCoeff, LeanPool.BounceInterface.transmit] at hone
  grind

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
    have hfrac : transFrac zL zR
        = 4 * zL * zR / ((zL + zR) * (zL + zR)) := by
      rw [transFrac_eq_transmittedEnergy,
        LeanPool.BounceInterface.transmittedEnergy_eq zL zR]
      grind
    rw [hfrac]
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
  simp only [transCoeff, LeanPool.BounceInterface.transmit]
  grind

/-! ## Identifiability of the impedance ratio -/
theorem reflCoeff_of_ratio {zL zR : Rat}
    (hL : 0 < zL) (_hR : 0 < zR) : reflCoeff zL zR
      = (zR / zL - 1) / (zR / zL + 1) := by
  unfold reflCoeff
  rw [LeanPool.BounceInterface.reflect_eq_bounce,
    LeanPool.BounceInterface.bounce_eq_rFromZRatio zR zL (by grind)]
  rfl

theorem ratio_of_reflCoeff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) : zR / zL
      = (1 + reflCoeff zL zR) / (1 - reflCoeff zL zR) := by
  have hq : (0 : Rat) < zR / zL := div_pos_of_pos_of_pos hR hL
  have hinv := LeanPool.BounceInterface.inversion (zR / zL)
    (by grind) (by grind)
  rw [reflCoeff_of_ratio hL hR]
  have hform : (zR / zL - 1) / (zR / zL + 1)
      = LeanPool.BounceInterface.rFromZRatio (zR / zL) := rfl
  rw [hform]
  exact hinv.symm

theorem transCoeff_of_ratio {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR = 2 * (zR / zL) / (zR / zL + 1) := by
  have hone := transCoeff_add_reflCoeff (zL := zL) (zR := zR) (by grind)
  rw [reflCoeff_of_ratio hL hR] at hone
  have hq : (0 : Rat) < zR / zL := div_pos_of_pos_of_pos hR hL
  have hden : zR / zL + 1 ≠ 0 := by grind
  grind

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
/-- Main: the interface outgoing amplitudes are the unique
pair matching pressure and velocity across the interface, at every step of the
-/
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
from the matching law. For nonzero one-sided incidence they are
the ratios of attained outgoing to incident amplitude. -/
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
  exact ⟨outL_one_sided h a, outR_one_sided h a,
    outR_other_sided h d, outL_other_sided h d,
    outL_decompose h a d, outR_decompose h a d,
    transCoeff_add_reflCoeff h, reflCoeffR_eq_neg h⟩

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

/-- Main: no reflection exactly when the impedances are
matched, and then transmission is the identity; matched media are transparent
-/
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

/-- Main: sign regimes and coefficient bounds. Reflection
is positive exactly when the right impedance is larger, negative exactly when it
-/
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

/-- Main: large- and small-impedance thresholds, positive
impedances only. Large right impedance: reflection above `1 - eps` and transmitted fraction below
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
