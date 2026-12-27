/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GriffithFlawInterface.Attainment
public import LeanPool.GriffithFlawInterface.Basic
public import LeanPool.GriffithFlawInterface.Evolution
public import LeanPool.GriffithFlawInterface.Falsification
public import LeanPool.GriffithFlawInterface.Interval
public import LeanPool.GriffithFlawInterface.Regimes

open LeanPool.GriffithFlawInterface

public section

/-! Submission statements are generated restatements
of the core mains and non-evidence; they differ from
Challenge only in proof terms. -/

public theorem flaw_profile_exact_submission :
    ∀ {s E g H sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hH : 0 < H) (_hsg : 0 < sigma)
    (_hlt : sigma < critWidth s E g) (_hH2 : sigma < H),
    0 < critWidth s E g ∧ 0 < barrier s E g ∧
    0 < margin s E g sigma ∧ 0 < slope s E g sigma ∧
    energy s E g sigma < barrier s E g ∧
    0 < energy s E g sigma ∧
    drive s E * critWidth s E g = g ∧
    barrier s E g = g * critWidth s E g ∧
    recSigma E g (critStressSq E g sigma) = sigma ∧
    (sigma < s → critWidth s E g < critWidth sigma E g) :=
  flaw_profile_exact

public theorem derived_energy_law_submission :
    ∀ {s E g : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g),
    (∀ a : Rat, energy s E g a
        = barrier s E g
          - drive s E * (a - critWidth s E g) ^ 2) ∧
    energy s E g (critWidth s E g) = barrier s E g ∧
    (∀ a : Rat, energy s E g a ≤ barrier s E g) ∧
    (∀ a : Rat, energy s E g a = barrier s E g
        ↔ a = critWidth s E g) ∧
    drive s E * critWidth s E g = g ∧
    barrier s E g = g * critWidth s E g ∧
    (∀ a d : Rat, energy s E g (a + d) - energy s E g a
        = d * (2 * g - drive s E * (2 * a + d))) ∧
    (∀ a : Rat, slope s E g a
        = 2 * drive s E * (critWidth s E g - a)) :=
  derived_energy_law

public theorem threshold_regime_exact_submission :
    ∀ {s E g sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hsg : 0 ≤ sigma),
    (0 < slope s E g sigma ↔ sigma < critWidth s E g) ∧
    (slope s E g sigma < 0 ↔ critWidth s E g < sigma) ∧
    (slope s E g sigma = 0 ↔ sigma = critWidth s E g) ∧
    (0 < margin s E g sigma ↔ sigma < critWidth s E g) ∧
    (margin s E g sigma < 0 ↔ critWidth s E g < sigma) ∧
    (0 < energy s E g sigma
        ↔ 0 < sigma ∧ sigma < 2 * critWidth s E g) ∧
    (0 < sigma → (sigma = critWidth s E g
        ↔ critStressSq E g sigma = s ^ 2)) :=
  threshold_regime_exact

public theorem width_flips_growth_submission :
    ∀ {s E g : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g),
    (∀ sigma : Rat, sigma < critWidth s E g
        → 0 < slope s E g sigma ∧ 0 < margin s E g sigma) ∧
    slope s E g (critWidth s E g) = 0 ∧
    margin s E g (critWidth s E g) = 0 ∧
    (∀ sigma : Rat, critWidth s E g < sigma
        → slope s E g sigma < 0 ∧ margin s E g sigma < 0) ∧
    drive s E * critWidth s E g = g ∧
    barrier s E g = g * critWidth s E g ∧
    energy s E g (critWidth s E g) = barrier s E g ∧
    energy s E g (2 * critWidth s E g) = 0 :=
  width_flips_growth

public theorem cross_readout_consistency_submission :
    ∀ {s t E g sigma : Rat} (_hs : 0 < s) (_ht : 0 < t)
    (_hE : 0 < E) (_hg : 0 < g) (_hsg : 0 < sigma),
    critWidth s E g / critWidth t E g = (t / s) ^ 2 ∧
    barrier s E g / barrier t E g = (t / s) ^ 2 ∧
    margin s E g sigma - margin t E g sigma
      = critWidth s E g - critWidth t E g ∧
    recSigma E g (critStressSq E g sigma) = sigma ∧
    critStressSq E g sigma * sigma = g * E ∧
    (s < t → critWidth t E g < critWidth s E g
        ∧ barrier t E g < barrier s E g) ∧
    (sigma = critWidth s E g
        ↔ critStressSq E g sigma = s ^ 2) :=
  cross_readout_consistency

public theorem width_identification_submission :
    ∀ {s E g : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g),
    (∀ a b : Rat, slope s E g a = slope s E g b → a = b) ∧
    (∀ a b : Rat, margin s E g a = margin s E g b → a = b) ∧
    (∀ a b : Rat, 0 < a → 0 < b
        → critStressSq E g a = critStressSq E g b → a = b) ∧
    (∀ a : Rat, energy s E g (2 * critWidth s E g - a)
        = energy s E g a) ∧
    energy s E g 0 = energy s E g (2 * critWidth s E g) ∧
    (0 : Rat) ≠ 2 * critWidth s E g ∧
    (∀ a b : Rat, a < b → slope s E g b < slope s E g a) :=
  width_identification

public theorem interval_readout_bounds_submission :
    ∀ {E g H sigma lo hi : Rat} (_hE : 0 < E) (_hg : 0 < g)
    (_hH : 0 < H) (_hsg : 0 < sigma) (_hlo : 0 < lo)
    (_hlohi : lo ≤ hi)
    (_h1 : lo ≤ critStressSq E g sigma)
    (_h2 : critStressSq E g sigma ≤ hi)
    (_h3 : sigma ≤ H),
    recSigma E g hi ≤ sigma ∧ sigma ≤ recSigma E g lo ∧
    sigma ≤ H ∧
    (∀ w : Rat, recSigma E g hi ≤ w → w ≤ recSigma E g lo
        → w ≤ H → ∃ r : Rat, lo ≤ r ∧ r ≤ hi
          ∧ recSigma E g r = w ∧ w ≤ H) ∧
    (∃ r : Rat, lo ≤ r ∧ r ≤ hi ∧ recSigma E g r
        = recSigma E g hi) ∧
    (recSigma E g lo ≤ H → ∃ r : Rat, lo ≤ r ∧ r ≤ hi
        ∧ recSigma E g r = recSigma E g lo) ∧
    (H ≤ recSigma E g lo → recSigma E g hi ≤ H
        → ∃ r : Rat, lo ≤ r ∧ r ≤ hi ∧ recSigma E g r = H) :=
  interval_readout_bounds

public theorem interval_width_bounds_submission :
    ∀ {s E g a b sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_ha : 0 < a) (_h1 : a ≤ sigma)
    (_h2 : sigma ≤ b),
    margin s E g b ≤ margin s E g sigma ∧
    margin s E g sigma ≤ margin s E g a ∧
    slope s E g b ≤ slope s E g sigma ∧
    slope s E g sigma ≤ slope s E g a ∧
    critStressSq E g b ≤ critStressSq E g sigma ∧
    critStressSq E g sigma ≤ critStressSq E g a ∧
    (b ≤ critWidth s E g → energy s E g a
        ≤ energy s E g sigma
        ∧ energy s E g sigma ≤ energy s E g b) :=
  interval_width_bounds

public theorem interval_common_width_submission :
    ∀ {E1 g1 E2 g2 sigma lo1 hi1 lo2 hi2 : Rat}
    (_hE1 : 0 < E1) (_hg1 : 0 < g1) (_hE2 : 0 < E2)
    (_hg2 : 0 < g2) (_hsg : 0 < sigma) (_hlo1 : 0 < lo1)
    (_hlo2 : 0 < lo2)
    (_h1 : lo1 ≤ critStressSq E1 g1 sigma)
    (_h2 : critStressSq E1 g1 sigma ≤ hi1)
    (_h3 : lo2 ≤ critStressSq E2 g2 sigma)
    (_h4 : critStressSq E2 g2 sigma ≤ hi2),
    recSigma E2 g2 hi2 ≤ recSigma E1 g1 lo1 ∧
    recSigma E1 g1 hi1 ≤ recSigma E2 g2 lo2 ∧
    recSigma E1 g1 hi1 ≤ sigma ∧
    sigma ≤ recSigma E1 g1 lo1 ∧
    recSigma E2 g2 hi2 ≤ sigma ∧
    sigma ≤ recSigma E2 g2 lo2 ∧
    (recSigma E1 g1 lo1 < recSigma E2 g2 hi2 → False) ∧
    (recSigma E2 g2 lo2 < recSigma E1 g1 hi1 → False) :=
  interval_common_width

public theorem width_ramp_evolution_submission :
    ∀ {s E g a0 d : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hd : 0 < d),
    (∀ n : Nat, rampWidth a0 d n = a0 + n * d) ∧
    (∃ n : Nat, critWidth s E g < rampWidth a0 d n
        ∧ ∀ m : Nat, n ≤ m
          → critWidth s E g < rampWidth a0 d m
            ∧ slope s E g (rampWidth a0 d m) < 0
            ∧ margin s E g (rampWidth a0 d m) < 0) ∧
    (∀ n : Nat, rampWidth a0 d n < critWidth s E g
        → 0 < slope s E g (rampWidth a0 d n)) ∧
    (∀ n : Nat, rampWidth a0 d n
        < rampWidth a0 d (n + 1)) :=
  width_ramp_evolution

public theorem crack_orbit_evolution_submission :
    ∀ {s E g lam a0 : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hlam : 0 < lam),
    (∀ n : Nat, crackOrbit lam (critWidth s E g) a0 n
        - critWidth s E g
        = (1 + lam) ^ n * (a0 - critWidth s E g)) ∧
    (∀ n : Nat, crackOrbit lam (critWidth s E g) a0 n
        = critWidth s E g
          + (1 + lam) ^ n * (a0 - critWidth s E g)) ∧
    (a0 ≠ critWidth s E g → ∀ n : Nat,
        crackOrbit lam (critWidth s E g) a0 n
          ≠ critWidth s E g) ∧
    (critWidth s E g < a0 → ∀ n : Nat,
        critWidth s E g
          < crackOrbit lam (critWidth s E g) a0 n
        ∧ crackOrbit lam (critWidth s E g) a0 n
          < crackOrbit lam (critWidth s E g) a0 (n + 1)) ∧
    (a0 < critWidth s E g → ∀ n : Nat,
        crackOrbit lam (critWidth s E g) a0 n
          < critWidth s E g
        ∧ crackOrbit lam (critWidth s E g) a0 (n + 1)
          < crackOrbit lam (critWidth s E g) a0 n) ∧
    (∀ n : Nat, energy s E g
        (crackOrbit lam (critWidth s E g) a0 n)
        = barrier s E g - drive s E
          * ((1 + lam) ^ n) ^ 2
          * (a0 - critWidth s E g) ^ 2) ∧
    (∀ n : Nat, crackOrbit lam (critWidth s E g)
        (critWidth s E g) n = critWidth s E g) :=
  crack_orbit_evolution

public theorem accumulation_exact_submission :
    ∀ {lam crit a0 a d r : Rat} (_hlam : 0 ≤ lam),
    (∀ n : Nat, (r - 1) * geom r n = r ^ n - 1) ∧
    (∀ n : Nat, accumOrbit lam crit a0 n
        = n * crit + (a0 - crit) * geom (1 + lam) n) ∧
    (∀ n : Nat, accumRamp a d n = n * a + d * tri n) ∧
    (∀ n : Nat, 2 * tri n = (n : Rat) * ((n : Rat) - 1)) ∧
    (∀ n : Nat, 1 + n * lam ≤ (1 + lam) ^ n) ∧
    (∀ n : Nat, 1 ≤ (1 + lam) ^ n) :=
  accumulation_exact

public theorem tolerance_attainment_submission :
    ∀ {s E g lam a0 : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hlam : 0 < lam),
    (critWidth s E g < a0 → ∀ B : Rat, ∃ n : Nat,
        B < crackOrbit lam (critWidth s E g) a0 n) ∧
    (a0 < critWidth s E g → ∀ eps : Rat, ∃ n : Nat,
        crackOrbit lam (critWidth s E g) a0 n < eps) ∧
    (∀ eps : Rat, 0 < eps → ∃ n : Nat, 0 < n
        ∧ critWidth (n * s) E g < eps) ∧
    (∀ B : Rat, ∃ n : Nat, 0 < n
        ∧ B < critWidth (s / n) E g) :=
  tolerance_attainment

public theorem finite_arrival_obstruction_submission :
    ∀ {s E g lam a0 : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hlam : 0 < lam),
    (a0 ≠ critWidth s E g → ∀ n : Nat,
        crackOrbit lam (critWidth s E g) a0 n
          ≠ critWidth s E g) ∧
    (∀ a : Rat, slope s E g a = 0
        ↔ a = critWidth s E g) ∧
    (∀ a : Rat, energy s E g a = barrier s E g
        ↔ a = critWidth s E g) ∧
    (∀ a : Rat, energy s E g a = 0
        ↔ a = 0 ∨ a = 2 * critWidth s E g) ∧
    (∀ a : Rat, energy s E g a ≤ barrier s E g) ∧
    (∀ r : Rat, r ≤ 0 → ∀ sigma : Rat, 0 < sigma
        → critStressSq E g sigma ≠ r) :=
  finite_arrival_obstruction

public theorem driven_attainment_submission :
    ∀ {s E g : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g),
    (∀ t : Rat, t ≤ critWidth s E g → ∃ sigma : Rat,
        0 ≤ sigma ∧ margin s E g sigma = t
        ∧ ∀ w : Rat, margin s E g w = t → w = sigma) ∧
    (∀ r : Rat, 0 < r → ∃ sigma : Rat, 0 < sigma
        ∧ critStressSq E g sigma = r
        ∧ ∀ w : Rat, 0 < w → critStressSq E g w = r
          → w = sigma) ∧
    (∀ t : Rat, t ≤ 2 * g → ∃ sigma : Rat, 0 ≤ sigma
        ∧ slope s E g sigma = t
        ∧ ∀ w : Rat, slope s E g w = t → w = sigma) ∧
    (∀ y : Rat, (∃ sigma : Rat, 0 ≤ sigma
        ∧ energy s E g sigma = y)
        ↔ ∃ d : Rat, d ^ 2 = (barrier s E g - y) / drive s E
          ∧ (0 ≤ critWidth s E g + d
            ∨ 0 ≤ critWidth s E g - d)) ∧
    (∀ y : Rat, barrier s E g < y → ∀ sigma : Rat,
        energy s E g sigma ≠ y) :=
  driven_attainment

public theorem admissible_regimes_submission :
    ∀ {s E g H sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hH : 0 < H) (_hsg : 0 ≤ sigma),
    0 < critWidth s E g ∧
    (∀ a : Rat, slope 0 E g a = 2 * g
        ∧ energy 0 E g a = 2 * g * a) ∧
    (∀ a b : Rat, a < b
        → energy 0 E g a < energy 0 E g b) ∧
    (∀ a : Rat, 0 < a → slope s E 0 a < 0) ∧
    critWidth s E 0 = 0 ∧ barrier s E 0 = 0 ∧
    (critWidth s E g < H
        → (∃ w : Rat, w < H ∧ slope s E g w < 0)
          ∧ ∃ w : Rat, 0 < w ∧ w < H
            ∧ 0 < slope s E g w) ∧
    (H ≤ critWidth s E g → ∀ w : Rat, w < H
        → 0 < slope s E g w) ∧
    (critWidth s E g = H → slope s E g H = 0) ∧
    (2 * critWidth s E g < sigma → energy s E g sigma < 0) ∧
    (0 < sigma → sigma < 2 * critWidth s E g
        → 0 < energy s E g sigma) ∧
    energy s E g (critWidth s E g / 2)
      = 3 * barrier s E g / 4 :=
  admissible_regimes

public theorem scaling_regimes_submission :
    ∀ {s E g sigma k : Rat} (_hk : k ≠ 0),
    critWidth (k * s) E g = critWidth s E g / k ^ 2 ∧
    barrier (k * s) E g = barrier s E g / k ^ 2 ∧
    critWidth s E (k * g) = k * critWidth s E g ∧
    barrier s E (k * g) = k ^ 2 * barrier s E g ∧
    critWidth s (k * E) g = k * critWidth s E g ∧
    barrier s (k * E) g = k * barrier s E g ∧
    drive (k * s) E = k ^ 2 * drive s E ∧
    margin s E (k * g) (k * sigma)
      = k * margin s E g sigma ∧
    energy s E (k * g) (k * sigma)
      = k ^ 2 * energy s E g sigma ∧
    critWidth (k * s) E (k ^ 2 * g) = critWidth s E g :=
  scaling_regimes

public theorem degeneracy_obstruction_submission :
    (¬ ∃ f : Rat → Rat, ∀ sigma : Rat, 0 ≤ sigma
        → f (energy 1 1 1 sigma) = sigma) ∧
    (¬ ∃ f : Rat → Rat, ∀ s E g sigma : Rat, 0 < s
        → 0 < E → 0 < g → 0 ≤ sigma
        → f (barrier s E g) = sigma) ∧
    (¬ ∃ f : Rat → Rat, ∀ E g sigma : Rat, 0 < E
        → 0 < g → 0 < sigma
        → f (critStressSq E g sigma) = sigma) :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_submission :
    ∀ {s E g H sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hH : 0 < H) (_hsg : 0 < sigma),
    (∀ y : Rat, barrier s E g < y
        → energy s E g sigma ≠ y) ∧
    (sigma < critWidth s E g → 0 < slope s E g sigma
        ∧ ¬ slope s E g sigma < 0) ∧
    (critWidth s E g < sigma → slope s E g sigma < 0
        ∧ ¬ 0 < slope s E g sigma) ∧
    (∀ r : Rat, critStressSq E g sigma = r
        → recSigma E g r = sigma
          ∧ (r ≠ s ^ 2 → sigma ≠ critWidth s E g)) ∧
    (∀ r : Rat, critStressSq E g sigma < r
        → recSigma E g r < sigma) ∧
    (∀ r : Rat, 0 < r → r < critStressSq E g sigma
        → sigma < recSigma E g r) ∧
    (∀ a : Rat, slope 0 E g a = 2 * g
        ∧ 0 < slope 0 E g a) ∧
    barrier s E g = g * critWidth s E g ∧
    drive s E * critWidth s E g = g ∧
    (H ≤ critWidth s E g → ∀ w : Rat, w < H
        → 0 < slope s E g w) :=
  falsification_kill_criteria

public theorem capstone_griffith_flaw_submission :
    ∀ {s E g H sigma lam : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hH : 0 < H) (_hsg : 0 < sigma)
    (_hlt : sigma < critWidth s E g) (_hH2 : sigma < H)
    (_hlam : 0 < lam),
    0 < critWidth s E g ∧ 0 < slope s E g sigma ∧
    0 < margin s E g sigma ∧
    energy s E g sigma < barrier s E g ∧
    drive s E * critWidth s E g = g ∧
    barrier s E g = g * critWidth s E g ∧
    recSigma E g (critStressSq E g sigma) = sigma ∧
    (∀ n : Nat, crackOrbit lam (critWidth s E g) sigma n
        < critWidth s E g) ∧
    (∀ B : Rat, critWidth s E g < sigma → ∃ n : Nat,
        B < crackOrbit lam (critWidth s E g) sigma n) ∧
    energy s E g (2 * critWidth s E g - sigma)
      = energy s E g sigma ∧
    (critWidth s E g < H
        → ∃ w : Rat, w < H ∧ slope s E g w < 0) ∧
    (H ≤ critWidth s E g → ∀ w : Rat, w < H
        → 0 < slope s E g w) :=
  capstone_griffith_flaw

