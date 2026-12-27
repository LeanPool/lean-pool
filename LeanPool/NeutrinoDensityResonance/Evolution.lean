/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.NeutrinoDensityResonance.Basic

import LeanPool.PreparedStability.Dynamics

/-! # Specified evolutions: density ramp, population
jump, width growth

Candidate model only. Claims only what Lean proves.
No added numbers: the ramp step, jump fraction, and
width drift are declared inputs, and every closed form
falls out of the specified dynamics.

Three evolutions are specified. The matter potential
ramps down by a declared step each step, as a neutrino
leaves dense matter; detuning therefore ramps up by
the same step and the gap squared is an exact
quadratic in the step count. The eigenstate population
evolves by a declared jump fraction pulling it toward
the equal split for jumps strictly between zero and one half. This
constant-jump subsystem uses a declared jump independently of width.
Its closed form is the corresponding power times the starting offset,
and the complement is conserved exactly. The interface width
grows by a declared drift, so adiabaticity grows
linearly and the jump bound falls. -/

namespace LeanPool.NeutrinoDensityResonance

public section

/-- Potential ramp: declared step down each step. -/
@[expose] def rampPotential (A0 d : Rat) (n : Nat) : Rat :=
  A0 - n * d

/-- Density ramp at declared density step. -/
@[expose] def rampDensity (rho0 d : Rat) (n : Nat) : Rat :=
  rho0 - n * d

/-- One population step at declared jump fraction. -/
@[expose] def popStep (J p : Rat) : Rat :=
  p + J * (1 - 2 * p)

/-- Population evolution by recursion. -/
@[expose] def popIter (J p0 : Rat) : Nat → Rat
  | 0 => p0
  | n + 1 => popStep J (popIter J p0 n)

/-- Width growth by declared drift each step. -/
@[expose] def sigmaIter (sigma0 d : Rat) (n : Nat) : Rat :=
  sigma0 + n * d

theorem rampPotential_zero (A0 d : Rat) :
    rampPotential A0 d 0 = A0 := by
  unfold rampPotential; grind

theorem rampPotential_succ (A0 d : Rat) (n : Nat) :
    rampPotential A0 d (n + 1)
      = rampPotential A0 d n - d := by
  unfold rampPotential
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [hcast]; grind

theorem rampPotential_step_diff (A0 d : Rat) (n : Nat) :
    rampPotential A0 d (n + 1) - rampPotential A0 d n
      = -d := by
  rw [rampPotential_succ]; grind

theorem rampPotential_strictAnti {A0 d : Rat}
    (hd : 0 < d) (n : Nat) :
    rampPotential A0 d (n + 1) < rampPotential A0 d n := by
  rw [rampPotential_succ]; grind

theorem rampPotential_add (A0 d : Rat) (m n : Nat) :
    rampPotential A0 d (m + n)
      = rampPotential (rampPotential A0 d m) d n := by
  unfold rampPotential
  have hcast : (((m + n : Nat)) : Rat)
      = (m : Rat) + (n : Rat) := by simp
  rw [hcast]; grind

theorem rampPotential_le_start {A0 d : Rat}
    (hd : 0 ≤ d) (n : Nat) :
    rampPotential A0 d n ≤ A0 := by
  unfold rampPotential
  have h := Rat.mul_nonneg (nat_cast_nonneg n) hd
  grind

theorem rampPotential_lt_start {A0 d : Rat}
    (hd : 0 < d) {n : Nat} (hn : 0 < n) :
    rampPotential A0 d n < A0 := by
  unfold rampPotential
  have h := Rat.mul_pos (nat_cast_pos hn) hd
  grind

theorem rampDensity_zero (rho0 d : Rat) :
    rampDensity rho0 d 0 = rho0 := by
  unfold rampDensity; grind

theorem rampDensity_succ (rho0 d : Rat) (n : Nat) :
    rampDensity rho0 d (n + 1)
      = rampDensity rho0 d n - d := by
  unfold rampDensity
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [hcast]; grind

theorem ramp_potential_of_density (k rho0 d : Rat)
    (n : Nat) :
    matterPotential k (rampDensity rho0 d n)
      = rampPotential (matterPotential k rho0) (k * d) n := by
  unfold matterPotential rampDensity rampPotential
  grind

theorem ramp_detuning (D c A0 d : Rat) (n : Nat) :
    detuning D c (rampPotential A0 d n)
      = detuning D c A0 + n * d := by
  unfold detuning rampPotential; grind

theorem ramp_detuning_succ (D c A0 d : Rat) (n : Nat) :
    detuning D c (rampPotential A0 d (n + 1))
      = detuning D c (rampPotential A0 d n) + d := by
  rw [ramp_detuning, ramp_detuning]
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [hcast]; grind

theorem ramp_detuning_strictMono {D c A0 d : Rat}
    (hd : 0 < d) (n : Nat) :
    detuning D c (rampPotential A0 d n)
      < detuning D c (rampPotential A0 d (n + 1)) := by
  rw [ramp_detuning_succ]; grind

theorem ramp_gapSq (D c s A0 d : Rat) (n : Nat) :
    gapSq D c s (rampPotential A0 d n)
      = (detuning D c A0 + n * d)
          * (detuning D c A0 + n * d)
        + (D * s) * (D * s) := by
  unfold gapSq
  rw [ramp_detuning]

theorem ramp_gapSq_ge_floor (D c s A0 d : Rat) (n : Nat) :
    (D * s) * (D * s)
      ≤ gapSq D c s (rampPotential A0 d n) :=
  gapSq_ge_floor D c s _

theorem ramp_sinSqM_le_one {D c s A0 d : Rat}
    (hD : 0 < D) (hs : 0 < s) (n : Nat) :
    sinSqM D c s (rampPotential A0 d n) ≤ 1 :=
  sinSqM_le_one hD hs

theorem ramp_at_resonance_iff {D c A0 d : Rat} (n : Nat) :
    rampPotential A0 d n = resonancePotential D c
      ↔ A0 - resonancePotential D c = n * d := by
  unfold rampPotential
  constructor <;> intro h <;> grind

theorem popStep_eq (J p : Rat) :
    popStep J p = (1 - 2 * J) * p + J := by
  unfold popStep; grind

theorem popStep_offset (J p : Rat) :
    popStep J p - 1 / 2 = (1 - 2 * J) * (p - 1 / 2) := by
  have pair : (popStep J p, 1 - popStep J p) =
      PreparedStability.relaxStep (2 * J) p (1 - p) := by
    unfold popStep PreparedStability.relaxStep
    apply Prod.ext <;> grind
  have difference := PreparedStability.relaxStep_diff (2 * J) p (1 - p)
  rw [← pair] at difference
  grind

theorem popStep_complement (J p : Rat) :
    1 - popStep J p = popStep J (1 - p) := by
  unfold popStep; grind

theorem popStep_fixed_half (J : Rat) :
    popStep J (1 / 2) = 1 / 2 := by
  unfold popStep; grind

theorem popStep_at_zero_jump (p : Rat) :
    popStep 0 p = p := by
  unfold popStep; grind

theorem popStep_at_half_jump (p : Rat) :
    popStep (1 / 2) p = 1 / 2 := by
  unfold popStep; grind

theorem popStep_at_full_jump (p : Rat) :
    popStep 1 p = 1 - p := by
  unfold popStep; grind

theorem popStep_toward_half {J p : Rat}
    (hJ0 : 0 < J) (hJ1 : J < 1 / 2) (hp : 1 / 2 < p) :
    1 / 2 < popStep J p ∧ popStep J p < p := by
  unfold popStep
  have h1 : 0 < J * (p - 1 / 2) :=
    Rat.mul_pos hJ0 (by grind)
  have h2 : 0 < (1 - 2 * J) * (p - 1 / 2) :=
    Rat.mul_pos (by grind) (by grind)
  constructor <;> grind

theorem popIter_zero (J p0 : Rat) :
    popIter J p0 0 = p0 := rfl

theorem popIter_succ (J p0 : Rat) (n : Nat) :
    popIter J p0 (n + 1) = popStep J (popIter J p0 n) :=
  rfl

theorem popIter_closed (J p0 : Rat) (n : Nat) :
    popIter J p0 n
      = 1 / 2 + powR (1 - 2 * J) n * (p0 - 1 / 2) := by
  induction n with
  | zero => grind [popIter, powR]
  | succ k ih =>
    have h := popStep_offset J (popIter J p0 k)
    rw [ih] at h
    rw [popIter_succ, powR_succ]
    grind

theorem popIter_offset (J p0 : Rat) (n : Nat) :
    popIter J p0 n - 1 / 2
      = powR (1 - 2 * J) n * (p0 - 1 / 2) := by
  rw [popIter_closed]; grind

theorem popIter_complement (J p0 : Rat) (n : Nat) :
    popIter J (1 - p0) n = 1 - popIter J p0 n := by
  rw [popIter_closed, popIter_closed]; grind

theorem popIter_conservation (J p0 : Rat) (n : Nat) :
    popIter J p0 n + popIter J (1 - p0) n = 1 := by
  rw [popIter_complement]; grind

theorem popIter_at_half (J : Rat) (n : Nat) :
    popIter J (1 / 2) n = 1 / 2 := by
  rw [popIter_closed]; grind

theorem popIter_zero_jump (p0 : Rat) (n : Nat) :
    popIter 0 p0 n = p0 := by
  rw [popIter_closed]
  have h : powR (1 - 2 * (0 : Rat)) n = 1 := by
    induction n with
    | zero => grind [powR]
    | succ k ih => rw [powR_succ, ih]; grind
  rw [h]; grind

theorem popIter_half_jump {p0 : Rat} {n : Nat}
    (hn : 0 < n) :
    popIter (1 / 2) p0 n = 1 / 2 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [popIter_succ, popStep_at_half_jump]

theorem popIter_abs_offset (J p0 : Rat) (n : Nat) :
    absR (popIter J p0 n - 1 / 2)
      = powR (absR (1 - 2 * J)) n * absR (p0 - 1 / 2) := by
  rw [popIter_offset, absR_mul, powR_abs]

theorem popIter_offset_strict_shrink {J p0 : Rat}
    (hJ0 : 0 < J) (hJ1 : J < 1 / 2) (hp : p0 ≠ 1 / 2)
    (n : Nat) :
    absR (popIter J p0 (n + 1) - 1 / 2)
      < absR (popIter J p0 n - 1 / 2) := by
  rw [popIter_abs_offset, popIter_abs_offset, powR_succ]
  have hfac : 0 < absR (1 - 2 * J) := by
    rw [absR_of_nonneg (by grind)]; grind
  have hfac1 : absR (1 - 2 * J) < 1 := by
    rw [absR_of_nonneg (by grind)]; grind
  have hpos : 0 < powR (absR (1 - 2 * J)) n
      * absR (p0 - 1 / 2) := by
    apply Rat.mul_pos (powR_pos hfac n)
    have hne : absR (p0 - 1 / 2) ≠ 0 := by
      intro hc
      have := absR_eq_zero.mp hc
      grind
    have := absR_nonneg (p0 - 1 / 2)
    grind
  have hmul := (Rat.mul_lt_mul_right hpos).mpr hfac1
  grind

theorem sigmaIter_zero (sigma0 d : Rat) :
    sigmaIter sigma0 d 0 = sigma0 := by
  unfold sigmaIter; grind

theorem sigmaIter_succ (sigma0 d : Rat) (n : Nat) :
    sigmaIter sigma0 d (n + 1)
      = sigmaIter sigma0 d n + d := by
  unfold sigmaIter
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [hcast]; grind

theorem sigmaIter_strictMono {sigma0 d : Rat}
    (hd : 0 < d) (n : Nat) :
    sigmaIter sigma0 d n < sigmaIter sigma0 d (n + 1) := by
  rw [sigmaIter_succ]; grind

theorem sigmaIter_pos {sigma0 d : Rat}
    (h0 : 0 < sigma0) (hd : 0 ≤ d) (n : Nat) :
    0 < sigmaIter sigma0 d n := by
  unfold sigmaIter
  have h := Rat.mul_nonneg (nat_cast_nonneg n) hd
  grind

theorem sigmaIter_add (sigma0 d : Rat) (m n : Nat) :
    sigmaIter sigma0 d (m + n)
      = sigmaIter (sigmaIter sigma0 d m) d n := by
  unfold sigmaIter
  have hcast : (((m + n : Nat)) : Rat)
      = (m : Rat) + (n : Rat) := by simp
  rw [hcast]; grind

theorem gamma_sigmaIter (D s sigma0 d delta : Rat)
    (n : Nat) :
    adiabaticGamma D s (sigmaIter sigma0 d n) delta
      = adiabaticGamma D s sigma0 delta
        + n * ((D * s) * (D * s) * d / delta) := by
  unfold adiabaticGamma sigmaIter
  by_cases hdel : delta = 0
  · rw [hdel]; grind
  · grind

theorem gamma_sigmaIter_strictMono {D s sigma0 d delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hd : 0 < d)
    (hdel : 0 < delta) (n : Nat) :
    adiabaticGamma D s (sigmaIter sigma0 d n) delta
      < adiabaticGamma D s (sigmaIter sigma0 d (n + 1))
        delta := by
  apply gamma_mono_sigma hD hs hdel
  exact sigmaIter_strictMono hd n

theorem jumpBound_sigmaIter_strictAnti
    {D s sigma0 d delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (h0 : 0 < sigma0)
    (hd : 0 < d) (hdel : 0 < delta) (n : Nat) :
    jumpBound (adiabaticGamma D s
        (sigmaIter sigma0 d (n + 1)) delta)
      < jumpBound (adiabaticGamma D s
          (sigmaIter sigma0 d n) delta) := by
  apply jumpBound_antitone
  · have hg := gamma_pos hD hs
      (sigmaIter_pos h0 (show (0 : Rat) ≤ d by grind) n) hdel
    grind
  · exact gamma_sigmaIter_strictMono hD hs hd hdel n

/-! ## Main results: evolutions -/

theorem density_ramp_evolution {D c s A0 d : Rat}
    (hD : 0 < D) (hs : 0 < s) (hd : 0 < d) (n : Nat) :
    rampPotential A0 d 0 = A0
      ∧ rampPotential A0 d (n + 1)
        = rampPotential A0 d n - d
      ∧ rampPotential A0 d (n + 1) < rampPotential A0 d n
      ∧ detuning D c (rampPotential A0 d n)
        = detuning D c A0 + n * d
      ∧ detuning D c (rampPotential A0 d n)
        < detuning D c (rampPotential A0 d (n + 1))
      ∧ gapSq D c s (rampPotential A0 d n)
        = (detuning D c A0 + n * d)
            * (detuning D c A0 + n * d)
          + (D * s) * (D * s)
      ∧ (D * s) * (D * s)
        ≤ gapSq D c s (rampPotential A0 d n)
      ∧ sinSqM D c s (rampPotential A0 d n) ≤ 1 := by
  refine ⟨rampPotential_zero A0 d,
    rampPotential_succ A0 d n,
    rampPotential_strictAnti hd n,
    ramp_detuning D c A0 d n,
    ramp_detuning_strictMono hd n,
    ramp_gapSq D c s A0 d n,
    ramp_gapSq_ge_floor D c s A0 d n,
    ramp_sinSqM_le_one hD hs n⟩

theorem population_jump_evolution {J p0 : Rat} (n : Nat) :
    popIter J p0 0 = p0
      ∧ popIter J p0 n
        = 1 / 2 + powR (1 - 2 * J) n * (p0 - 1 / 2)
      ∧ popIter J p0 n + popIter J (1 - p0) n = 1
      ∧ popIter J (1 / 2) n = 1 / 2
      ∧ popIter 0 p0 n = p0
      ∧ absR (popIter J p0 n - 1 / 2)
        = powR (absR (1 - 2 * J)) n * absR (p0 - 1 / 2) := by
  refine ⟨popIter_zero J p0,
    popIter_closed J p0 n,
    popIter_conservation J p0 n,
    popIter_at_half J n,
    popIter_zero_jump p0 n,
    popIter_abs_offset J p0 n⟩

theorem width_gamma_evolution {D s sigma0 d delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (h0 : 0 < sigma0)
    (hd : 0 < d) (hdel : 0 < delta) (n : Nat) :
    sigmaIter sigma0 d 0 = sigma0
      ∧ sigmaIter sigma0 d (n + 1)
        = sigmaIter sigma0 d n + d
      ∧ sigmaIter sigma0 d n < sigmaIter sigma0 d (n + 1)
      ∧ 0 < sigmaIter sigma0 d n
      ∧ adiabaticGamma D s (sigmaIter sigma0 d n) delta
        = adiabaticGamma D s sigma0 delta
          + n * ((D * s) * (D * s) * d / delta)
      ∧ adiabaticGamma D s (sigmaIter sigma0 d n) delta
        < adiabaticGamma D s (sigmaIter sigma0 d (n + 1))
          delta
      ∧ jumpBound (adiabaticGamma D s
            (sigmaIter sigma0 d (n + 1)) delta)
        < jumpBound (adiabaticGamma D s
            (sigmaIter sigma0 d n) delta) := by
  refine ⟨sigmaIter_zero sigma0 d,
    sigmaIter_succ sigma0 d n,
    sigmaIter_strictMono hd n,
    sigmaIter_pos h0 (show (0 : Rat) ≤ d by grind) n,
    gamma_sigmaIter D s sigma0 d delta n,
    gamma_sigmaIter_strictMono hD hs hd hdel n,
    jumpBound_sigmaIter_strictAnti hD hs h0 hd hdel n⟩
