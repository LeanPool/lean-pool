/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.NeutrinoDensityResonance.Basic
public import LeanPool.NeutrinoDensityResonance.Evolution

/-! # Attainment: crossing, driven targets, survival

Candidate model only. Claims only what Lean proves.
No added numbers: steps, fractions, drifts, and
tolerances are declared inputs.

The ramp crosses resonance in finite steps from above,
and the crossing step is bracketed: one step the
potential is still above resonance, the next it is at
or below. The algebraic ramp can overshoot to a negative potential.
A positive step no greater than the resonant potential guarantees a
nonnegative crossing bracket. Exact resonance is equivalent to the
declared drop being a whole number of declared
steps. The driven jump solves the unrestricted rational equation for
a start off the equal split. A declared target may require a jump
outside the physical interval.
Population offset attains every tolerance when the
jump fraction is strictly between none and half, but
exact arrival at the equal split in finite steps
forces the start to be the equal split or the jump to
be exactly half. Width growth attains the adiabatic
threshold and every gamma target above the start. -/

namespace LeanPool.NeutrinoDensityResonance

public section

theorem ramp_eventually_below {A0 d x : Rat}
    (hd : 0 < d) : ∃ n : Nat, rampPotential A0 d n < x := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((A0 - x) / d)
  refine ⟨n, ?_⟩
  unfold rampPotential
  rw [Rat.div_lt_iff hd] at hn
  have hmul := (Rat.mul_lt_mul_right hd).mpr hn
  have he : (A0 - x) / d * d = A0 - x := by grind
  grind

theorem ramp_eventually_le {A0 d x : Rat}
    (hd : 0 < d) : ∃ n : Nat, rampPotential A0 d n ≤ x := by
  obtain ⟨n, hn⟩ := ramp_eventually_below (A0 := A0)
    (d := d) (x := x) hd
  exact ⟨n, by grind⟩

theorem ramp_crossing_bracket {D c A0 d : Rat}
    (hd : 0 < d) (hstart : resonancePotential D c < A0) :
    ∃ n : Nat,
      resonancePotential D c < rampPotential A0 d n
      ∧ rampPotential A0 d (n + 1)
        ≤ resonancePotential D c := by
  obtain ⟨n, hn⟩ := ramp_eventually_le (A0 := A0) (d := d)
    (x := resonancePotential D c) hd
  induction n with
  | zero =>
    rw [rampPotential_zero] at hn
    grind
  | succ k ih =>
    by_cases hk : rampPotential A0 d k
        ≤ resonancePotential D c
    · obtain ⟨m, hm1, hm2⟩ := ih hk
      exact ⟨m, hm1, hm2⟩
    · exact ⟨k, by grind, hn⟩

/-- If the downward step is at most the resonance potential, both
points of the finite crossing bracket are in the nonnegative domain. -/
theorem ramp_crossing_nonnegative {D c A0 d : Rat}
    (step_pos : 0 < d) (small_step : d ≤ resonancePotential D c)
    (start_above : resonancePotential D c < A0) :
    ∃ n : Nat, resonancePotential D c < rampPotential A0 d n ∧
      0 ≤ rampPotential A0 d (n + 1) ∧ rampPotential A0 d (n + 1) ≤ resonancePotential D c := by
  obtain ⟨n, before, after⟩ := ramp_crossing_bracket step_pos start_above
  refine ⟨n, before, ?_, after⟩
  rw [rampPotential_succ]
  grind

theorem ramp_crossing_detuning_sign {D c A0 d : Rat}
    (hd : 0 < d) (hstart : resonancePotential D c < A0) :
    ∃ n : Nat,
      detuning D c (rampPotential A0 d n) < 0
      ∧ 0 ≤ detuning D c (rampPotential A0 d (n + 1)) := by
  obtain ⟨n, hn1, hn2⟩ := ramp_crossing_bracket hd hstart
  refine ⟨n, detuning_neg_iff.mpr hn1, ?_⟩
  unfold detuning resonancePotential at *
  grind

theorem ramp_exact_resonance_iff {D c A0 d : Rat} :
    (∃ n : Nat, rampPotential A0 d n
        = resonancePotential D c)
      ↔ ∃ n : Nat, A0 - resonancePotential D c = n * d := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (ramp_at_resonance_iff n).mp hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (ramp_at_resonance_iff n).mpr hn⟩

theorem ramp_exact_resonance_sinSqM {D c s A0 d : Rat}
    (hD : 0 < D) (hs : 0 < s) {n : Nat}
    (hn : rampPotential A0 d n = resonancePotential D c) :
    sinSqM D c s (rampPotential A0 d n) = 1 := by
  rw [hn]
  exact sinSqM_at_resonance hD hs

theorem driven_step_attains {D c A0 : Rat} :
    rampPotential A0 (A0 - resonancePotential D c) 1
      = resonancePotential D c := by
  unfold rampPotential; grind

theorem driven_step_unique {D c A0 d : Rat}
    (h : rampPotential A0 d 1 = resonancePotential D c) :
    d = A0 - resonancePotential D c := by
  unfold rampPotential at h; grind

theorem driven_density_attains {D c k : Rat}
    (hk : k ≠ 0) :
    matterPotential k (resonanceDensity D c k)
      = resonancePotential D c :=
  resonanceDensity_potential hk

theorem driven_density_unique {D c k rho : Rat}
    (hk : 0 < k)
    (h : matterPotential k rho = resonancePotential D c) :
    rho = resonanceDensity D c k :=
  (density_at_resonance_iff hk).mp h

theorem driven_sigma_attains {D s delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta) :
    adiabaticGamma D s (sigmaStar D s delta) delta = 1 :=
  gamma_at_sigmaStar hD hs hdel

theorem driven_sigma_unique {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta)
    (h : adiabaticGamma D s sigma delta = 1) :
    sigma = sigmaStar D s delta :=
  (gamma_eq_one_iff hD hs hdel).mp h

theorem driven_jump_attains {p target : Rat}
    (hp : p ≠ 1 / 2) :
    popStep ((target - p) / (1 - 2 * p)) p = target := by
  unfold popStep
  have hne : (1 : Rat) - 2 * p ≠ 0 := by grind
  grind

theorem driven_jump_unique {J p target : Rat}
    (hp : p ≠ 1 / 2) (h : popStep J p = target) :
    J = (target - p) / (1 - 2 * p) := by
  unfold popStep at h
  have hne : (1 : Rat) - 2 * p ≠ 0 := by grind
  grind

theorem sigmaIter_eventually_ge {sigma0 d x : Rat}
    (hd : 0 < d) : ∃ n : Nat, x ≤ sigmaIter sigma0 d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((x - sigma0) / d)
  refine ⟨n, ?_⟩
  unfold sigmaIter
  rw [Rat.div_lt_iff hd] at hn
  have hmul := (Rat.mul_lt_mul_right hd).mpr hn
  have he : (x - sigma0) / d * d = x - sigma0 := by grind
  grind

theorem gamma_eventually_ge_one {D s sigma0 d delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hd : 0 < d)
    (hdel : 0 < delta) :
    ∃ n : Nat,
      1 ≤ adiabaticGamma D s (sigmaIter sigma0 d n) delta := by
  obtain ⟨n, hn⟩ := sigmaIter_eventually_ge (sigma0 := sigma0)
    (d := d) (x := sigmaStar D s delta) hd
  exact ⟨n, (gamma_ge_one_iff hD hs hdel).mpr hn⟩

theorem gamma_eventually_gt {D s sigma0 d delta x : Rat}
    (hD : 0 < D) (hs : 0 < s) (hd : 0 < d)
    (hdel : 0 < delta) :
    ∃ n : Nat,
      x < adiabaticGamma D s (sigmaIter sigma0 d n) delta := by
  obtain ⟨m, hm⟩ := sigmaIter_eventually_ge
    (sigma0 := sigma0) (d := d)
    (x := sigmaStar D s delta * (absR x + 1)) hd
  refine ⟨m, ?_⟩
  have hgamma2 : absR x + 1 ≤ adiabaticGamma D s
      (sigmaIter sigma0 d m) delta := by
    unfold adiabaticGamma sigmaStar at *
    have hpos : 0 < (D * s) * (D * s) :=
      Rat.mul_pos (Rat.mul_pos hD hs) (Rat.mul_pos hD hs)
    rw [le_div_of_pos hdel]
    have hmul := Rat.mul_le_mul_of_nonneg_left hm
      (by grind : (0 : Rat) ≤ (D * s) * (D * s))
    have he : (D * s) * (D * s)
        * (delta / ((D * s) * (D * s)) * (absR x + 1))
        = delta * (absR x + 1) := by
      have hne : (D * s) * (D * s) ≠ 0 := by grind
      grind
    grind
  have hx := le_absR x
  grind

theorem survival_tolerance {J p0 eps : Rat}
    (hJ0 : 0 < J) (hJ1 : J < 1 / 2) (heps : 0 < eps) :
    ∃ n : Nat, absR (popIter J p0 n - 1 / 2) < eps := by
  by_cases hp : p0 = 1 / 2
  · exact ⟨0, by rw [popIter_zero, hp]; grind [absR]⟩
  · have hfac0 : 0 ≤ absR (1 - 2 * J) := absR_nonneg _
    have hfac1 : absR (1 - 2 * J) < 1 := by
      rw [absR_of_nonneg (by grind)]; grind
    have hoff : 0 < absR (p0 - 1 / 2) := by
      have hne : absR (p0 - 1 / 2) ≠ 0 := by
        intro hc
        have := absR_eq_zero.mp hc
        grind
      have := absR_nonneg (p0 - 1 / 2)
      grind
    obtain ⟨n, hn⟩ := powR_tendsto_zero hfac0 hfac1
      (eps := eps / absR (p0 - 1 / 2))
      (div_pos_of_pos_of_pos heps hoff)
    refine ⟨n, ?_⟩
    rw [popIter_abs_offset]
    have hmul := (Rat.mul_lt_mul_right hoff).mpr hn
    have he : eps / absR (p0 - 1 / 2)
        * absR (p0 - 1 / 2) = eps := by grind
    grind

theorem survival_finite_exact_forces {J p0 : Rat}
    {n : Nat} (_hn : 0 < n)
    (h : popIter J p0 n = 1 / 2) :
    p0 = 1 / 2 ∨ J = 1 / 2 := by
  have hoff := popIter_offset J p0 n
  rw [h] at hoff
  have h1 : powR (1 - 2 * J) n * (p0 - 1 / 2) = 0 := by
    grind
  cases Rat.mul_eq_zero.mp h1 with
  | inl h2 =>
    right
    by_cases hJ : (1 : Rat) - 2 * J = 0
    · grind
    · exact absurd h2 (powR_ne_zero hJ n)
  | inr h2 =>
    left; grind

theorem survival_never_exact {J p0 : Rat}
    (hp : p0 ≠ 1 / 2) (hJ : J ≠ 1 / 2) {n : Nat}
    (hn : 0 < n) :
    popIter J p0 n ≠ 1 / 2 := by
  intro h
  cases survival_finite_exact_forces hn h with
  | inl h1 => exact hp h1
  | inr h1 => exact hJ h1

theorem jumpBound_eventually_lt {D s sigma0 d delta eps : Rat}
    (hD : 0 < D) (hs : 0 < s) (h0 : 0 < sigma0)
    (hd : 0 < d) (hdel : 0 < delta) (heps : 0 < eps) :
    ∃ n : Nat,
      jumpBound (adiabaticGamma D s
        (sigmaIter sigma0 d n) delta) < eps := by
  obtain ⟨n, hn⟩ := gamma_eventually_gt (D := D) (s := s)
    (sigma0 := sigma0) (d := d) (delta := delta)
    (x := 1 / eps) hD hs hd hdel
  refine ⟨n, ?_⟩
  unfold jumpBound
  have hg : 0 < adiabaticGamma D s
      (sigmaIter sigma0 d n) delta :=
    gamma_pos hD hs
      (sigmaIter_pos h0 (show (0 : Rat) ≤ d by grind) n)
      hdel
  rw [Rat.div_lt_iff (by grind :
    (0 : Rat) < 1 + adiabaticGamma D s
      (sigmaIter sigma0 d n) delta)]
  have h1 : (1 : Rat) / eps
      < adiabaticGamma D s (sigmaIter sigma0 d n) delta :=
    hn
  rw [Rat.div_lt_iff heps] at h1
  have hmul := (Rat.mul_lt_mul_left heps).mpr
    (show (1 : Rat) / eps
      < 1 + adiabaticGamma D s (sigmaIter sigma0 d n) delta
      by grind)
  have he : eps * (1 / eps) = 1 := by grind
  grind

/-! ## Main results: attainment -/

theorem resonance_crossing_attainment {D c s A0 d : Rat}
    (hD : 0 < D) (hs : 0 < s) (hd : 0 < d)
    (hstart : resonancePotential D c < A0) :
    (∃ n : Nat,
      resonancePotential D c < rampPotential A0 d n
      ∧ rampPotential A0 d (n + 1)
        ≤ resonancePotential D c)
      ∧ (∃ n : Nat,
        detuning D c (rampPotential A0 d n) < 0
        ∧ 0 ≤ detuning D c (rampPotential A0 d (n + 1)))
      ∧ ((∃ n : Nat, rampPotential A0 d n
            = resonancePotential D c)
        ↔ ∃ n : Nat,
            A0 - resonancePotential D c = n * d)
      ∧ (∀ n : Nat, rampPotential A0 d n
            = resonancePotential D c
          → sinSqM D c s (rampPotential A0 d n) = 1) := by
  refine ⟨ramp_crossing_bracket hd hstart,
    ramp_crossing_detuning_sign hd hstart,
    ramp_exact_resonance_iff,
    fun n hn => ramp_exact_resonance_sinSqM hD hs hn⟩

theorem driven_attainment {D c s k A0 p target delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hk : 0 < k)
    (hdel : 0 < delta) (hp : p ≠ 1 / 2) :
    rampPotential A0 (A0 - resonancePotential D c) 1
        = resonancePotential D c
      ∧ (∀ d : Rat, rampPotential A0 d 1
            = resonancePotential D c
          → d = A0 - resonancePotential D c)
      ∧ matterPotential k (resonanceDensity D c k)
        = resonancePotential D c
      ∧ (∀ rho : Rat, matterPotential k rho
            = resonancePotential D c
          → rho = resonanceDensity D c k)
      ∧ adiabaticGamma D s (sigmaStar D s delta) delta = 1
      ∧ (∀ sigma : Rat,
          adiabaticGamma D s sigma delta = 1
          → sigma = sigmaStar D s delta)
      ∧ popStep ((target - p) / (1 - 2 * p)) p = target
      ∧ (∀ J : Rat, popStep J p = target
          → J = (target - p) / (1 - 2 * p)) := by
  refine ⟨driven_step_attains,
    fun d hd => driven_step_unique hd,
    driven_density_attains (by grind),
    fun rho hr => driven_density_unique hk hr,
    driven_sigma_attains hD hs hdel,
    fun sigma hsig => driven_sigma_unique hD hs hdel hsig,
    driven_jump_attains hp,
    fun J hJ => driven_jump_unique hp hJ⟩

theorem survival_attainment {J p0 eps : Rat}
    (hJ0 : 0 < J) (hJ1 : J < 1 / 2) (heps : 0 < eps)
    (hp : p0 ≠ 1 / 2) :
    (∃ n : Nat, absR (popIter J p0 n - 1 / 2) < eps)
      ∧ (∀ n : Nat, 0 < n → popIter J p0 n ≠ 1 / 2)
      ∧ (∀ n : Nat, absR (popIter J p0 (n + 1) - 1 / 2)
          < absR (popIter J p0 n - 1 / 2)) := by
  refine ⟨survival_tolerance hJ0 hJ1 heps,
    fun n hn => survival_never_exact hp (by grind) hn,
    fun n => popIter_offset_strict_shrink hJ0 hJ1 hp n⟩
