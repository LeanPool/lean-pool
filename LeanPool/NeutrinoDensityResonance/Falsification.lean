/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.NeutrinoDensityResonance.Attainment
public import LeanPool.NeutrinoDensityResonance.Basic
public import LeanPool.NeutrinoDensityResonance.Evolution
public import LeanPool.NeutrinoDensityResonance.Regimes

/-! # Falsification kill criteria and capstone

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input.

Each kill criterion is a proved impossibility in the
model. Observing any one of them, under the declared
inputs, kills the candidate as specified, with no
refit: mixing above one, maximal mixing off resonance,
gap below its floor, antineutrino resonance with
positive vacuum term and positive matter potential, potential recovered from mixing
alone on both sides, ramp rising outward, population
offset growing under a strict jump fraction, exact
finite arrival at the equal split from off split,
wider interface less adiabatic, jump bound rising
with width. -/

namespace LeanPool.NeutrinoDensityResonance

public section

theorem kill_mixing_above_one {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s) :
    ¬ 1 < sinSqM D c s A := by
  have h := sinSqM_le_one (D := D) (c := c) (s := s)
    (A := A) hD hs
  grind

theorem kill_maximal_off_resonance {D c s A : Rat}
    (hD : 0 < D) (hs : 0 < s)
    (h : A ≠ resonancePotential D c) :
    sinSqM D c s A ≠ 1 := by
  intro hc
  exact h ((sinSqM_eq_one_iff hD hs).mp hc)

theorem kill_gap_below_floor {D c s A : Rat} :
    ¬ gapSq D c s A < (D * s) * (D * s) := by
  have h := gapSq_ge_floor D c s A
  grind

theorem kill_antineutrino_resonance {D c A : Rat}
    (hD : 0 < D) (hc : 0 < c) (hA : 0 < A) :
    antiPotential A ≠ resonancePotential D c := by
  intro hc2
  apply anti_no_resonance hD hc hA
  rw [hc2]
  exact detuning_at_resonance D c

theorem kill_ramp_rising {A0 d : Rat} (hd : 0 < d)
    (n : Nat) :
    ¬ rampPotential A0 d n ≤ rampPotential A0 d (n + 1) := by
  have h := rampPotential_strictAnti (A0 := A0) (d := d)
    hd n
  grind

theorem kill_offset_growing {J p0 : Rat}
    (hJ0 : 0 < J) (hJ1 : J < 1 / 2) (hp : p0 ≠ 1 / 2)
    (n : Nat) :
    ¬ absR (popIter J p0 n - 1 / 2)
      ≤ absR (popIter J p0 (n + 1) - 1 / 2) := by
  have h := popIter_offset_strict_shrink hJ0 hJ1 hp n
  grind

theorem kill_finite_exact_arrival {J p0 : Rat}
    (hp : p0 ≠ 1 / 2) (hJ : J ≠ 1 / 2) {n : Nat}
    (hn : 0 < n) :
    popIter J p0 n ≠ 1 / 2 :=
  survival_never_exact hp hJ hn

theorem kill_wider_less_adiabatic {D s sigma1 sigma2 delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hdel : 0 < delta)
    (h : sigma1 < sigma2) :
    ¬ adiabaticGamma D s sigma2 delta
      ≤ adiabaticGamma D s sigma1 delta := by
  have hlt := gamma_mono_sigma hD hs hdel h
  grind

theorem kill_jump_rising_with_width
    {D s sigma1 sigma2 delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (h1 : 0 < sigma1)
    (hdel : 0 < delta) (h : sigma1 < sigma2) :
    ¬ jumpBound (adiabaticGamma D s sigma1 delta)
      ≤ jumpBound (adiabaticGamma D s sigma2 delta) := by
  have hlt := width_comparison_jump hD hs h1 hdel h
  grind

theorem kill_side_recovery {D c s A : Rat}
    (h : A ≠ resonancePotential D c) :
    ¬ ∃ f : Rat → Rat,
      ∀ x : Rat, f (sinSqM D c s x) = x :=
  side_obstruction_sinSqM h

/-! ## Main results: falsification and capstone -/

theorem falsification_kill_criteria {D c s A A0 d J p0
    sigma1 sigma2 delta : Rat}
    (hD : 0 < D) (hc : 0 < c) (hs : 0 < s) (hA : 0 < A)
    (hd : 0 < d) (hJ0 : 0 < J) (hJ1 : J < 1 / 2)
    (hp : p0 ≠ 1 / 2) (h1 : 0 < sigma1)
    (hdel : 0 < delta) (hsigma : sigma1 < sigma2)
    (hoff : A ≠ resonancePotential D c) (n : Nat) :
    (¬ 1 < sinSqM D c s A)
      ∧ sinSqM D c s A ≠ 1
      ∧ (¬ gapSq D c s A < (D * s) * (D * s))
      ∧ antiPotential A ≠ resonancePotential D c
      ∧ (¬ rampPotential A0 d n
          ≤ rampPotential A0 d (n + 1))
      ∧ (¬ absR (popIter J p0 n - 1 / 2)
          ≤ absR (popIter J p0 (n + 1) - 1 / 2))
      ∧ (∀ m : Nat, 0 < m → popIter J p0 m ≠ 1 / 2)
      ∧ (¬ adiabaticGamma D s sigma2 delta
          ≤ adiabaticGamma D s sigma1 delta)
      ∧ (¬ jumpBound (adiabaticGamma D s sigma1 delta)
          ≤ jumpBound (adiabaticGamma D s sigma2 delta))
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ x : Rat, f (sinSqM D c s x) = x) := by
  refine ⟨kill_mixing_above_one hD hs,
    kill_maximal_off_resonance hD hs hoff,
    kill_gap_below_floor,
    kill_antineutrino_resonance hD hc hA,
    kill_ramp_rising hd n,
    kill_offset_growing hJ0 hJ1 hp n,
    fun m hm => kill_finite_exact_arrival hp
      (by grind) hm,
    kill_wider_less_adiabatic hD hs hdel hsigma,
    kill_jump_rising_with_width hD hs h1 hdel hsigma,
    kill_side_recovery hoff⟩

theorem capstone_neutrino_density_resonance {D c s k A0 d
    J p0 sigma delta eps : Rat}
    (hD : 0 < D) (hc : 0 < c) (hs : 0 < s) (hk : 0 < k)
    (hd : 0 < d) (hstart : resonancePotential D c < A0)
    (hJ0 : 0 < J) (hJ1 : J < 1 / 2) (hp : p0 ≠ 1 / 2)
    (hsigma : 0 < sigma) (hdel : 0 < delta)
    (heps : 0 < eps) :
    sinSqM D c s (resonancePotential D c) = 1
      ∧ matterPotential k (resonanceDensity D c k)
        = resonancePotential D c
      ∧ (∃ n : Nat,
          resonancePotential D c < rampPotential A0 d n
          ∧ rampPotential A0 d (n + 1)
            ≤ resonancePotential D c)
      ∧ (∀ A : Rat, 0 < A
          → detuning D c (antiPotential A) ≠ 0
            ∧ sinSqM D c s (antiPotential A)
              < sinSqM D c s A)
      ∧ (∃ n : Nat, absR (popIter J p0 n - 1 / 2) < eps)
      ∧ (∀ n : Nat, 0 < n → popIter J p0 n ≠ 1 / 2)
      ∧ adiabaticGamma D s (sigmaStar D s delta) delta = 1
      ∧ (1 ≤ adiabaticGamma D s sigma delta
        ↔ sigmaStar D s delta ≤ sigma)
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ x : Rat, f (sinSqM D c s x) = x) := by
  have _hsigma_pos := hsigma
  refine ⟨sinSqM_at_resonance hD hs,
    resonanceDensity_potential (by grind),
    ramp_crossing_bracket hd hstart,
    fun A hA => ⟨anti_no_resonance hD hc hA,
      anti_sinSqM_lt hD hc hs hA⟩,
    survival_tolerance hJ0 hJ1 heps,
    fun n hn => survival_never_exact hp (by grind) hn,
    gamma_at_sigmaStar hD hs hdel,
    gamma_ge_one_iff hD hs hdel,
    side_obstruction_sinSqM (by grind :
      A0 ≠ resonancePotential D c)⟩
