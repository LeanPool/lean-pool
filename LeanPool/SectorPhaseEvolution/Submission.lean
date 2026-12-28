/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Attainment
public import LeanPool.SectorPhaseEvolution.Basic
public import LeanPool.SectorPhaseEvolution.Evolution
public import LeanPool.SectorPhaseEvolution.PreparedBridge
public import LeanPool.SectorPhaseEvolution.Falsification
public import LeanPool.SectorPhaseEvolution.PairExchange
public import LeanPool.SectorPhaseEvolution.Stability
meta import LeanPoolLinters.Challenge

/-! # Sector phase evolution exercises

Each exercise states one main result of the project
with its full quantified type. -/

open LeanPool.SectorPhaseEvolution

challenge_pair

public theorem problem_mean_evolve_preserved : ∀ {p : SectorParams}, 0 < p.sectors →
    ∀ (s : SectorState) (t : Nat), mean p (evolve p s t) = mean p s :=
  mean_evolve_preserved

public theorem problem_explicit_sector_evolution : ∀ {p : SectorParams}, 0 <
    p.sectors → ∀ (s : SectorState) (t i : Nat), (evolve p s t).x i = mean p s
    + powR (factor p) t * deviation p s i ∧ mean p (evolve p s t) = mean p s ∧
    deviation p (evolve p s t) i = powR (factor p) t * deviation p s i :=
  explicit_sector_evolution

public theorem problem_variance_evolve_exact : ∀ {p : SectorParams}, 0 < p.sectors →
    ∀ (s : SectorState) (t : Nat), variance p (evolve p s t) = powR (factor p)
    t * powR (factor p) t * variance p s ∧ variance p (step p s) = factor p *
    factor p * variance p s :=
  variance_evolve_exact

public theorem problem_uniform_attainment_iff : ∀ {p : SectorParams}, 0 < p.sectors →
    ∀ (s : SectorState) (t : Nat), UniformOn p (evolve p s t) ↔ powR (factor
    p) t = 0 ∨ UniformOn p s :=
  uniform_attainment_iff

public theorem problem_prepared_attainment_iff : ∀ {p : SectorParams}, 0 < p.sectors
    → ∀ (s : SectorState) (t : Nat), PreparedOn p (evolve p s t) ↔ mean p s =
    p.critical ∧ (powR (factor p) t = 0 ∨ UniformOn p s) :=
  prepared_attainment_iff

public theorem problem_one_step_attainment_characterised : ∀ {p : SectorParams}, 0 <
    p.sectors → (p.coupling = 1 → ∀ (s : SectorState), mean p s = p.critical →
    PreparedOn p (evolve p s 1)) ∧ ((∃ s, ¬UniformOn p s ∧ UniformOn p (evolve
    p s 1)) → p.coupling = 1) :=
  one_step_attainment_characterised

public theorem problem_driven_prepared_attainment : ∀ {p : SectorParams}, 0 <
    p.sectors → ∀ (s : SectorState) {t : Nat}, (t : Rat) ≠ 0 → ∃ g, g =
    (p.critical - mean p s) / (t : Rat) ∧ mean p (evolveDriven p g s t) =
    p.critical ∧ variance p (evolveDriven p g s t) = powR (factor p) t * powR
    (factor p) t * variance p s ∧ (p.coupling = 1 → PreparedOn p (evolveDriven
    p g s t)) :=
  driven_prepared_attainment

public theorem problem_attainment_nonunique : ∀ {p : SectorParams}, p.sectors = 2 →
    p.coupling = 1 → ∀ {d : Rat}, d ≠ 0 → PreparedOn p (evolve p
    (preparedState p) 1) ∧ PreparedOn p (evolve p (splitState p.critical d) 1)
    ∧ (splitState p.critical d).x 0 ≠ (preparedState p).x 0 ∧ variance p
    (splitState p.critical d) ≠ variance p (preparedState p) :=
  attainment_nonunique

public theorem problem_prepared_state_stable : ∀ {p : SectorParams}, 0 < p.sectors →
    0 ≤ p.coupling ∧ p.coupling ≤ 2 → (∀ (t : Nat), PreparedOn p (evolve p
    (preparedState p) t)) ∧ (∀ (s : SectorState) (t : Nat), mean p s =
    p.critical → variance p (evolve p s t) ≤ variance p s ∧ variance p (evolve
    p s (t + 1)) ≤ variance p (evolve p s t)) ∧ ∀ (s : SectorState) (t i :
    Nat), absRat (deviation p (evolve p s t) i) ≤ absRat (deviation p s i) :=
  prepared_state_stable

public theorem problem_stability_band_iff : ∀ {p : SectorParams}, p.sectors = 2 → ((∀
    (s : SectorState), variance p (step p s) ≤ variance p s) ↔ 0 ≤ p.coupling
    ∧ p.coupling ≤ 2) :=
  stability_band_iff

public theorem problem_strict_contraction_interior : ∀ {p : SectorParams}, 0 <
    p.sectors → 0 < p.coupling ∧ p.coupling < 2 → ∀ {s : SectorState},
    ¬UniformOn p s → ∀ {t : Nat}, t ≠ 0 → variance p (step p s) < variance p s
    ∧ variance p (evolve p s t) < variance p s :=
  strict_contraction_interior

public theorem problem_phase_sign_and_overshoot : ∀ {p : SectorParams}, 0 < p.sectors
    → ∀ {s : SectorState}, mean p s = p.critical → (0 ≤ p.coupling ∧
    p.coupling ≤ 1 → ∀ (t i : Nat), (p.critical ≤ s.x i → p.critical ≤ (evolve
    p s t).x i) ∧ (s.x i ≤ p.critical → (evolve p s t).x i ≤ p.critical)) ∧ (1
    < p.coupling → ∀ (i : Nat), p.critical < s.x i → (step p s).x i <
    p.critical) ∧ (p.coupling < 0 → ∀ (i : Nat), p.critical < s.x i → s.x i <
    (step p s).x i) :=
  phase_sign_and_overshoot

public theorem problem_split_sector_witness : ∀ {p : SectorParams}, p.sectors = 2 → ∀
    (d : Rat) (t : Nat), mean p (splitState p.critical d) = p.critical ∧
    (evolve p (splitState p.critical d) t).x 0 = p.critical + powR (factor p)
    t * d ∧ (evolve p (splitState p.critical d) t).x 1 = p.critical - powR
    (factor p) t * d ∧ variance p (evolve p (splitState p.critical d) t) =
    powR (factor p) t * powR (factor p) t * (2 * (d * d)) ∧ (PreparedOn p
    (evolve p (splitState p.critical d) t) ↔ powR (factor p) t = 0 ∨ d = 0) :=
  split_sector_witness

public theorem problem_falsification_no_go : ∀ {p : SectorParams}, 0 < p.sectors → (∀
    (s : SectorState), mean p s ≠ p.critical → ∀ (t : Nat), ¬PreparedOn p
    (evolve p s t)) ∧ (0 ≤ p.coupling ∧ p.coupling ≤ 2 → ∀ (s : SectorState)
    (t : Nat), variance p (evolve p s t) ≤ variance p s) ∧ (0 ≤ p.coupling ∧
    p.coupling ≤ 1 → ∀ (s : SectorState) (t i : Nat), mean p s = p.critical →
    p.critical ≤ s.x i → p.critical ≤ (evolve p s t).x i) ∧ (p.coupling ≠ 1 →
    ∀ (s : SectorState), ¬UniformOn p s → ∀ (t : Nat), ¬UniformOn p (evolve p
    s t)) ∧ (p.sectors = 2 → p.coupling < 0 ∨ 2 < p.coupling → ∀ (d : Rat), d
    ≠ 0 → variance p (splitState p.critical d) < variance p (step p
    (splitState p.critical d))) :=
  falsification_no_go

public theorem problem_capstone_sector_phase_evolution : ∀ {p : SectorParams}, 0 <
    p.sectors → 0 ≤ p.coupling ∧ p.coupling ≤ 2 → ∀ {s : SectorState}, mean p
    s = p.critical → ∀ (t : Nat), mean p (evolve p s t) = p.critical ∧ (∀ (i :
    Nat), (evolve p s t).x i = p.critical + powR (factor p) t * deviation p s
    i) ∧ variance p (evolve p s t) = powR (factor p) t * powR (factor p) t *
    variance p s ∧ variance p (evolve p s t) ≤ variance p s ∧ (p.coupling ≤ 1
    → ∀ (i : Nat), (p.critical ≤ s.x i → p.critical ≤ (evolve p s t).x i) ∧
    (s.x i ≤ p.critical → (evolve p s t).x i ≤ p.critical)) ∧ (PreparedOn p
    (evolve p s t) ↔ powR (factor p) t = 0 ∨ UniformOn p s) ∧ PreparedOn p
    (evolve p (preparedState p) t) :=
  capstone_sector_phase_evolution

public theorem problem_two_sector_evolve_eq_prepared_relaxIter :
    ∀ {p : SectorParams}, p.sectors = 2 → ∀ (s : SectorState) (t : Nat),
      ((evolve p s t).x 0, (evolve p s t).x 1) =
        LeanPool.PreparedStability.relaxIter p.coupling t (s.x 0, s.x 1) :=
  _root_.LeanPool.SectorPhaseEvolution.two_sector_evolve_eq_prepared_relaxIter

public theorem problem_variance_split_of_two_le :
    ∀ {p : SectorParams}, 2 ≤ p.sectors → ∀ c d : Rat,
      variance p (splitState c d) = 2 * (d * d) :=
  _root_.LeanPool.SectorPhaseEvolution.variance_split_of_two_le

public theorem problem_critical_mean_variance_band_iff :
    ∀ {p : SectorParams}, 2 ≤ p.sectors →
      ((∀ s : SectorState, mean p s = p.critical → variance p (step p s) ≤ variance p s) ↔
        0 ≤ p.coupling ∧ p.coupling ≤ 2) :=
  _root_.LeanPool.SectorPhaseEvolution.critical_mean_variance_band_iff

public theorem problem_variance_band_all_counts :
    ∀ {p : SectorParams},
      ((∀ s : SectorState, variance p (step p s) ≤ variance p s) ↔
        p.sectors ≤ 1 ∨ (0 ≤ p.coupling ∧ p.coupling ≤ 2)) :=
  _root_.LeanPool.SectorPhaseEvolution.variance_band_all_counts

public theorem problem_driven_prepared_iff : ∀ {p : SectorParams}, 0 < p.sectors →
    ∀ (g : Rat) (s : SectorState) (t : Nat),
    PreparedOn p (evolveDriven p g s t) ↔
    mean p s + (t : Rat) * g = p.critical ∧
    (powR (factor p) t = 0 ∨ UniformOn p s) :=
  driven_prepared_iff

public theorem problem_variance_evolve_le_of_band : ∀ {p : SectorParams}, 0 < p.sectors →
    0 ≤ p.coupling ∧ p.coupling ≤ 2 →
    ∀ (s : SectorState) (t : Nat),
    variance p (evolve p s t) ≤ variance p s :=
  variance_evolve_le_of_band

public theorem problem_variance_pairExchangeStep :
    ∀ {p : SectorParams}, 2 ≤ p.sectors → ∀ (exchange : Rat) (s : SectorState),
      variance p (pairExchangeStep p exchange s) =
        (factor p - 2 * exchange) ^ 2 * pairContrastEnergy s +
          factor p ^ 2 * remainingVariance p s :=
  variance_pairExchangeStep

public theorem problem_pairExchange_variance_band_iff :
    ∀ {p : SectorParams}, 3 ≤ p.sectors → ∀ exchange : Rat,
      ((∀ s : SectorState, variance p (pairExchangeStep p exchange s) ≤ variance p s) ↔
        (0 ≤ p.coupling ∧ p.coupling ≤ 2) ∧
          (0 ≤ p.coupling + 2 * exchange ∧ p.coupling + 2 * exchange ≤ 2)) :=
  pairExchange_variance_band_iff
