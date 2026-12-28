/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.NeutrinoDensityResonance.Attainment
public import LeanPool.NeutrinoDensityResonance.Basic
public import LeanPool.NeutrinoDensityResonance.Evolution
public import LeanPool.NeutrinoDensityResonance.Falsification
public import LeanPool.NeutrinoDensityResonance.Regimes
public import LeanPool.NeutrinoDensityResonance.WidthDynamics

open LeanPool.NeutrinoDensityResonance

challenge_pair

public theorem known_msw_relations_challenge :
    ∀ {D c s k rho A : Rat}
    (_hD : 0 < D) (_hc : 0 < c) (_hs : 0 < s) (_hk : 0 < k)
    (_hrho : 0 < rho),
      matterPotential k (resonanceDensity D c k)
        = resonancePotential D c
      ∧ 0 < resonanceDensity D c k
      ∧ 0 < matterPotential k rho
      ∧ 0 < gapSq D c s A
      ∧ (D * s) * (D * s) ≤ gapSq D c s A
      ∧ 0 < sinSqM D c s A
      ∧ sinSqM D c s A ≤ 1
      ∧ 0 ≤ cosSqM D c s A
      ∧ cosSqM D c s A < 1
      ∧ sinSqM D c s A + cosSqM D c s A = 1 := known_msw_relations

public theorem resonance_maximal_mixing_challenge :
    ∀ {D c s A : Rat}
    (_hD : 0 < D) (_hs : 0 < s),
      (sinSqM D c s A = 1 ↔ A = resonancePotential D c)
      ∧ (gapSq D c s A = (D * s) * (D * s)
        ↔ A = resonancePotential D c)
      ∧ (cosSqM D c s A = 0 ↔ A = resonancePotential D c)
      ∧ (detuning D c A = 0 ↔ A = resonancePotential D c)
      ∧ sinSqM D c s (resonancePotential D c) = 1
      ∧ gapSq D c s (resonancePotential D c)
        = (D * s) * (D * s)
      ∧ (A ≠ resonancePotential D c
        → sinSqM D c s A < 1
          ∧ (D * s) * (D * s) < gapSq D c s A)
      ∧ sinSqM D c s (2 * resonancePotential D c - A)
        = sinSqM D c s A
      ∧ gapSq D c s (2 * resonancePotential D c - A)
        = gapSq D c s A := resonance_maximal_mixing

public theorem adiabatic_width_threshold_challenge :
    ∀ {D s sigma delta : Rat}
    (_hD : 0 < D) (_hs : 0 < s) (_hsig : 0 < sigma)
    (_hdel : 0 < delta),
      0 < adiabaticGamma D s sigma delta
      ∧ 0 < sigmaStar D s delta
      ∧ adiabaticGamma D s (sigmaStar D s delta) delta = 1
      ∧ (1 ≤ adiabaticGamma D s sigma delta
        ↔ sigmaStar D s delta ≤ sigma)
      ∧ (adiabaticGamma D s sigma delta < 1
        ↔ sigma < sigmaStar D s delta)
      ∧ (adiabaticGamma D s sigma delta = 1
        ↔ sigma = sigmaStar D s delta)
      ∧ jumpBound (adiabaticGamma D s sigma delta) < 1
      ∧ (jumpBound (adiabaticGamma D s sigma delta) ≤ 1 / 2
        ↔ sigmaStar D s delta ≤ sigma) := adiabatic_width_threshold

public theorem density_ramp_evolution_challenge :
    ∀ {D c s A0 d : Rat}
    (_hD : 0 < D) (_hs : 0 < s) (_hd : 0 < d) (n : Nat),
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
      ∧ sinSqM D c s (rampPotential A0 d n) ≤ 1 := density_ramp_evolution

public theorem population_jump_evolution_challenge :
    ∀ {J p0 : Rat} (n : Nat),
      popIter J p0 0 = p0
      ∧ popIter J p0 n
        = 1 / 2 + (1 - 2 * J) ^ n * (p0 - 1 / 2)
      ∧ popIter J p0 n + popIter J (1 - p0) n = 1
      ∧ popIter J (1 / 2) n = 1 / 2
      ∧ popIter 0 p0 n = p0
      ∧ Rat.abs (popIter J p0 n - 1 / 2)
        = (Rat.abs (1 - 2 * J)) ^ n * Rat.abs (p0 - 1 / 2) := population_jump_evolution

public theorem width_gamma_evolution_challenge :
    ∀ {D s sigma0 d delta : Rat}
    (_hD : 0 < D) (_hs : 0 < s) (_h0 : 0 < sigma0)
    (_hd : 0 < d) (_hdel : 0 < delta) (n : Nat),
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
            (sigmaIter sigma0 d n) delta) := width_gamma_evolution

public theorem resonance_crossing_attainment_challenge :
    ∀ {D c s A0 d : Rat}
    (_hD : 0 < D) (_hs : 0 < s) (_hd : 0 < d)
    (_hstart : resonancePotential D c < A0),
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
          → sinSqM D c s (rampPotential A0 d n) = 1) := resonance_crossing_attainment

public theorem driven_attainment_challenge :
    ∀ {D c s k A0 p target delta : Rat}
    (_hD : 0 < D) (_hs : 0 < s) (_hk : 0 < k)
    (_hdel : 0 < delta) (_hp : p ≠ 1 / 2),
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
          → J = (target - p) / (1 - 2 * p)) := driven_attainment

public theorem survival_attainment_challenge :
    ∀ {J p0 eps : Rat}
    (_hJ0 : 0 < J) (_hJ1 : J < 1 / 2) (_heps : 0 < eps)
    (_hp : p0 ≠ 1 / 2),
      (∃ n : Nat, Rat.abs (popIter J p0 n - 1 / 2) < eps)
      ∧ (∀ n : Nat, 0 < n → popIter J p0 n ≠ 1 / 2)
      ∧ (∀ n : Nat, Rat.abs (popIter J p0 (n + 1) - 1 / 2)
          < Rat.abs (popIter J p0 n - 1 / 2)) := survival_attainment

public theorem antineutrino_sign_obstruction_challenge :
    ∀ {D c s k rho A : Rat}
    (_hD : 0 < D) (_hc : 0 < c) (_hs : 0 < s) (_hk : 0 < k)
    (_hrho : 0 < rho) (_hA : 0 < A),
      detuning D c (antiPotential A) ≠ 0
      ∧ detuning D c
          (antiPotential (matterPotential k rho)) ≠ 0
      ∧ gapSq D c s A < gapSq D c s (antiPotential A)
      ∧ sinSqM D c s (antiPotential A) < sinSqM D c s A
      ∧ sinSqM D c s (antiPotential A) < 1
      ∧ sinSqM D c s (resonancePotential D c) = 1 := antineutrino_sign_obstruction

public theorem resonance_side_obstruction_challenge :
    ∀ {D c s A : Rat}
    (_h : A ≠ resonancePotential D c),
      sinSqM D c s (2 * resonancePotential D c - A)
        = sinSqM D c s A
      ∧ gapSq D c s (2 * resonancePotential D c - A)
        = gapSq D c s A
      ∧ 2 * resonancePotential D c - A ≠ A
      ∧ (¬ ∃ f : Rat → Rat → Rat,
          f (sinSqM D c s A) (gapSq D c s A) = A
          ∧ f (sinSqM D c s
                (2 * resonancePotential D c - A))
              (gapSq D c s
                (2 * resonancePotential D c - A))
            = 2 * resonancePotential D c - A)
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ x : Rat, f (sinSqM D c s x) = x) := resonance_side_obstruction

public theorem density_identification_from_cos_challenge :
    ∀ {D c s A gap : Rat}
    (_hgap : 0 < gap)
    (_hgapSq : gap * gap = gapSq D c s A),
      A = resonancePotential D c - cosM D c A gap * gap
      ∧ cosM D c A gap * cosM D c A gap = cosSqM D c s A
      ∧ (cosM D c A gap = 0 ↔ A = resonancePotential D c)
      ∧ (A < resonancePotential D c → 0 < cosM D c A gap)
      ∧ (resonancePotential D c < A → cosM D c A gap < 0)
      ∧ cosM D c (2 * resonancePotential D c - A) gap
        = -cosM D c A gap := density_identification_from_cos

public theorem width_comparison_challenge :
    ∀ {D s sigma1 sigma2 delta1 delta2 : Rat}
    (_hD : 0 < D) (_hs : 0 < s) (_h1 : 0 < sigma1)
    (_hd1 : 0 < delta1) (_hsigma : sigma1 < sigma2)
    (_hdelta : delta1 < delta2),
      adiabaticGamma D s sigma1 delta1
        < adiabaticGamma D s sigma2 delta1
      ∧ jumpBound (adiabaticGamma D s sigma2 delta1)
        < jumpBound (adiabaticGamma D s sigma1 delta1)
      ∧ adiabaticGamma D s sigma1 delta2
        < adiabaticGamma D s sigma1 delta1
      ∧ jumpBound (adiabaticGamma D s sigma1 delta1)
        < jumpBound (adiabaticGamma D s sigma1 delta2) := width_comparison

public theorem falsification_kill_criteria_challenge :
    ∀ {D c s A A0 d J p0
    sigma1 sigma2 delta : Rat}
    (_hD : 0 < D) (_hc : 0 < c) (_hs : 0 < s) (_hA : 0 < A)
    (_hd : 0 < d) (_hJ0 : 0 < J) (_hJ1 : J < 1 / 2)
    (_hp : p0 ≠ 1 / 2) (_h1 : 0 < sigma1)
    (_hdel : 0 < delta) (_hsigma : sigma1 < sigma2)
    (_hoff : A ≠ resonancePotential D c) (n : Nat),
      (¬ 1 < sinSqM D c s A)
      ∧ sinSqM D c s A ≠ 1
      ∧ (¬ gapSq D c s A < (D * s) * (D * s))
      ∧ antiPotential A ≠ resonancePotential D c
      ∧ (¬ rampPotential A0 d n
          ≤ rampPotential A0 d (n + 1))
      ∧ (¬ Rat.abs (popIter J p0 n - 1 / 2)
          ≤ Rat.abs (popIter J p0 (n + 1) - 1 / 2))
      ∧ (∀ m : Nat, 0 < m → popIter J p0 m ≠ 1 / 2)
      ∧ (¬ adiabaticGamma D s sigma2 delta
          ≤ adiabaticGamma D s sigma1 delta)
      ∧ (¬ jumpBound (adiabaticGamma D s sigma1 delta)
          ≤ jumpBound (adiabaticGamma D s sigma2 delta))
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ x : Rat, f (sinSqM D c s x) = x) := falsification_kill_criteria

public theorem capstone_neutrino_density_resonance_challenge :
    ∀ {D c s k A0 d
    J p0 sigma delta eps : Rat}
    (_hD : 0 < D) (_hc : 0 < c) (_hs : 0 < s) (_hk : 0 < k)
    (_hd : 0 < d) (_hstart : resonancePotential D c < A0)
    (_hJ0 : 0 < J) (_hJ1 : J < 1 / 2) (_hp : p0 ≠ 1 / 2)
    (_hdel : 0 < delta)
    (_heps : 0 < eps),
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
      ∧ (∃ n : Nat, Rat.abs (popIter J p0 n - 1 / 2) < eps)
      ∧ (∀ n : Nat, 0 < n → popIter J p0 n ≠ 1 / 2)
      ∧ adiabaticGamma D s (sigmaStar D s delta) delta = 1
      ∧ (1 ≤ adiabaticGamma D s sigma delta
        ↔ sigmaStar D s delta ≤ sigma)
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ x : Rat, f (sinSqM D c s x) = x) := capstone_neutrino_density_resonance

public theorem width_constrained_jump_dynamics_challenge :
    ∀ {D s sigma delta
    p0 eps : Rat}
    (_hD : 0 < D) (_hs : 0 < s) (_hsig : 0 < sigma)
    (_hdel : 0 < delta) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1)
    (_hp : p0 ≠ 1 / 2) (_heps : 0 < eps) (n : Nat),
    0 < widthJump D s sigma delta
      ∧ widthJump D s sigma delta < 1 / 2
      ∧ 1 - 2 * widthJump D s sigma delta
        = adiabaticGamma D s sigma delta
          / (1 + adiabaticGamma D s sigma delta)
      ∧ (widthJump D s sigma delta ≤ 1 / 4
        ↔ sigmaStar D s delta ≤ sigma)
      ∧ popIter (widthJump D s sigma delta) p0 n
        = 1 / 2 + (1 - 2 * widthJump D s sigma delta) ^ n
            * (p0 - 1 / 2)
      ∧ popIter (widthJump D s sigma delta) p0 n
          + popIter (widthJump D s sigma delta)
              (1 - p0) n = 1
      ∧ 0 ≤ popIter (widthJump D s sigma delta) p0 n
      ∧ popIter (widthJump D s sigma delta) p0 n ≤ 1
      ∧ (∃ m : Nat,
          Rat.abs (popIter (widthJump D s sigma delta)
            p0 m - 1 / 2) < eps)
      ∧ (∀ m : Nat, 0 < m
          → popIter (widthJump D s sigma delta) p0 m
            ≠ 1 / 2)
      ∧ Rat.abs (popIter (widthJump D s sigma delta)
            p0 (n + 1) - 1 / 2)
          < Rat.abs (popIter (widthJump D s sigma delta)
            p0 n - 1 / 2) := width_constrained_jump_dynamics

public theorem pair_relaxation_identification_challenge :
    ∀ {D s sigma1 sigma2
    delta p : Rat}
    (_hD : 0 < D) (_hs : 0 < s) (_h1 : 0 < sigma1)
    (_hdel : 0 < delta) (_hsigma : sigma1 < sigma2),
    pairPopStep (widthJump D s sigma1 delta) p
        = (p - (2 * widthJump D s sigma1 delta)
              * ((p - (1 - p)) / 2),
            (1 - p) + (2 * widthJump D s sigma1 delta)
              * ((p - (1 - p)) / 2))
      ∧ (pairPopStep (widthJump D s sigma1 delta) p).1
          + (pairPopStep (widthJump D s sigma1 delta)
              p).2 = 1
      ∧ (pairPopStep (widthJump D s sigma1 delta) p).1
          - (pairPopStep (widthJump D s sigma1 delta)
              p).2
        = (1 - 2 * widthJump D s sigma1 delta)
            * (p - (1 - p))
      ∧ widthJump D s sigma2 delta
          < widthJump D s sigma1 delta
      ∧ 1 - 2 * widthJump D s sigma1 delta
          < 1 - 2 * widthJump D s sigma2 delta := pair_relaxation_identification

public theorem physical_input_scope_challenge :
    ∀ {D c s k A gap p target A0 d
    rho : Rat} {n : Nat}
    (_hs : 0 < s)
    (_hgap : 0 < gap)
    (_hgapSq : gap * gap = gapSq D c s A)
    (_hk : k ≠ 0) (_hp : p < 1 / 2),
    0 < s ∧
    A = resonancePotential D c - cosM D c A gap * gap
      ∧ cosM D c A gap * cosM D c A gap
        = cosSqM D c s A
      ∧ (∀ gap' : Rat, gap' < 0
          → A < resonancePotential D c
          → cosM D c A gap' < 0)
      ∧ (matterPotential k rho
            = resonancePotential D c
          → rho = resonanceDensity D c k)
      ∧ matterPotential 0 1 = matterPotential 0 2
      ∧ (1 : Rat) ≠ 2
      ∧ (1 - 1 / 4 : Rat) / (1 - 2 * (1 / 4)) = 3 / 2
      ∧ ¬ (3 / 2 : Rat) ≤ 1 / 2
      ∧ ((0 ≤ (target - p) / (1 - 2 * p)
            ∧ (target - p) / (1 - 2 * p) ≤ 1 / 2)
          ↔ p ≤ target ∧ target ≤ 1 / 2)
      ∧ (rampPotential A0 d n < d
          → rampPotential A0 d (n + 1) < 0)
      ∧ (∀ A' : Rat, 0 < A' → D * c = -A'
          → detuning D c (antiPotential A') = 0)
      ∧ (∀ A' : Rat, 0 < D * c → 0 < A'
          → detuning D c (antiPotential A') ≠ 0) := physical_input_scope

/-- Exercise for `ramp_crossing_nonnegative`. -/
public theorem ramp_crossing_nonnegative_challenge :
    ∀ {D c A0 d : Rat}
    (_step_pos : 0 < d) (_small_step : d ≤ resonancePotential D c)
    (_start_above : resonancePotential D c < A0),
    ∃ n : Nat, resonancePotential D c < rampPotential A0 d n ∧
      0 ≤ rampPotential A0 d (n + 1) ∧ rampPotential A0 d (n + 1) ≤ resonancePotential D c :=
  ramp_crossing_nonnegative

/-- Exercise for `matter_density_from_signed_cosine`. -/
public theorem matter_density_from_signed_cosine_challenge :
    ∀ {D c s k rho gap : Rat}
    (_coupling : k ≠ 0) (_gap_pos : 0 < gap)
    (_gap_square : gap * gap = gapSq D c s (matterPotential k rho)),
    rho = (resonancePotential D c - cosM D c (matterPotential k rho) gap * gap) / k ∧
      cosM D c (matterPotential k rho) gap * cosM D c (matterPotential k rho) gap =
        cosSqM D c s (matterPotential k rho) :=
  matter_density_from_signed_cosine

/-- Exercise for `width_jump_bounds`. -/
public theorem width_jump_bounds_challenge :
    ∀ {D s delta sigma ceiling : Rat}
    (_splitting : 0 < D) (_mixing : 0 < s) (_change_pos : 0 < delta)
    (_threshold : sigmaStar D s delta ≤ sigma) (_bounded : sigma ≤ ceiling),
    0 < widthJump D s ceiling delta ∧
      widthJump D s ceiling delta ≤ widthJump D s sigma delta ∧
      widthJump D s sigma delta ≤ 1 / 4 :=
  width_jump_bounds

/-- Exercise for `width_population_strict_decay`. -/
public theorem width_population_strict_decay_challenge :
    ∀ {D s delta p0 : Rat} {width : Nat → Rat}
    (_splitting : 0 < D) (_mixing : 0 < s) (_change_pos : 0 < delta)
    (n : Nat) (_width_pos : 0 < width n) (_off_split : widthPopulation D s delta width p0 n ≠ 1 / 2),
    Rat.abs (widthPopulation D s delta width p0 (n + 1) - 1 / 2) <
      Rat.abs (widthPopulation D s delta width p0 n - 1 / 2) :=
  width_population_strict_decay

/-- Exercise for `width_population_geometric_decay`. -/
public theorem width_population_geometric_decay_challenge :
    ∀ {D s delta ceiling : Rat} {width : Nat → Rat} (p0 : Rat)
    (_splitting : 0 < D) (_mixing : 0 < s) (_change_pos : 0 < delta)
    (_lower : ∀ n, sigmaStar D s delta ≤ width n) (_upper : ∀ n, width n ≤ ceiling) (n : Nat),
    Rat.abs (widthPopulation D s delta width p0 n - 1 / 2) ≤
      (1 - 2 * widthJump D s ceiling delta) ^ n * Rat.abs (p0 - 1 / 2) :=
  width_population_geometric_decay

/-- Exercise for `width_population_physical_convergence`. -/
public theorem width_population_physical_convergence_challenge :
    ∀ {D s delta ceiling p0 : Rat} {width : Nat → Rat}
    (_splitting : 0 < D) (_mixing : 0 < s) (_change_pos : 0 < delta)
    (_lower : ∀ n, sigmaStar D s delta ≤ width n) (_upper : ∀ n, width n ≤ ceiling)
    (_initial_nonneg : 0 ≤ p0) (_initial_le_one : p0 ≤ 1),
    (∀ n, 0 ≤ widthPopulation D s delta width p0 n ∧ widthPopulation D s delta width p0 n ≤ 1) ∧
      (∀ tolerance : Rat, 0 < tolerance → ∃ start : Nat, ∀ n, start ≤ n →
        Rat.abs (widthPopulation D s delta width p0 n - 1 / 2) < tolerance) :=
  width_population_physical_convergence

public theorem driven_jump_admissible_iff_challenge :
    ∀ {p target : Rat} (_hp : p < 1 / 2),
    (0 ≤ (target - p) / (1 - 2 * p) ∧ (target - p) / (1 - 2 * p) ≤ 1 / 2)
      ↔ p ≤ target ∧ target ≤ 1 / 2 :=
  driven_jump_admissible_iff

public theorem width_population_offset_product_challenge :
    ∀ (D s delta : Rat) (width : Nat → Rat) (p0 : Rat) (n : Nat),
    widthPopulation D s delta width p0 n - 1 / 2 =
      ((List.range n).foldl
        (fun product i => product * (1 - 2 * widthJump D s (width i) delta)) 1) *
        (p0 - 1 / 2) :=
  width_population_offset_product

public theorem width_population_ceiling_exact_challenge :
    ∀ {D s delta ceiling : Rat} (p0 : Rat)
    (_splitting : 0 < D) (_mixing : 0 < s) (_change_pos : 0 < delta)
    (_threshold : sigmaStar D s delta ≤ ceiling) (n : Nat),
    Rat.abs (widthPopulation D s delta (fun _ => ceiling) p0 n - 1 / 2) =
      (1 - 2 * widthJump D s ceiling delta) ^ n * Rat.abs (p0 - 1 / 2) :=
  width_population_ceiling_exact
