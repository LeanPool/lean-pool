/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SectorPhaseEvolution.Attainment
public import LeanPool.SectorPhaseEvolution.Basic
public import LeanPool.SectorPhaseEvolution.Evolution
public import LeanPool.SectorPhaseEvolution.Falsification
public import LeanPool.SectorPhaseEvolution.PreparedBridge
public import LeanPool.SectorPhaseEvolution.Stability

/-! # Sector phase evolution exercises

Each exercise states one main result of the project
with its full quantified type. The two-sector update
itself is PreparedStability's (see PreparedBridge);
these mains are the bridge plus the finite-family
attainment, driven, variance-non-growth, phase-sign,
and falsification layer. -/

open LeanPool.SectorPhaseEvolution

theorem problem_two_sector_evolve_eq_prepared_relaxIter : ∀ {p : SectorParams}, p.sectors = 2 →
    ∀ (s : SectorState) (t : Nat), ((evolve p s t).x 0,
    (evolve p s t).x 1) = LeanPool.PreparedStability.relaxIter
    p.coupling t (s.x 0, s.x 1) :=
  two_sector_evolve_eq_prepared_relaxIter

theorem problem_uniform_attainment_iff : ∀ {p : SectorParams}, 0 < p.sectors →
    ∀ (s : SectorState) (t : Nat), UniformOn p (evolve p s t) ↔ powR (factor
    p) t = 0 ∨ UniformOn p s :=
  uniform_attainment_iff

theorem problem_prepared_attainment_iff : ∀ {p : SectorParams}, 0 < p.sectors
    → ∀ (s : SectorState) (t : Nat), PreparedOn p (evolve p s t) ↔ mean p s =
    p.critical ∧ (powR (factor p) t = 0 ∨ UniformOn p s) :=
  prepared_attainment_iff

theorem problem_one_step_attainment_characterised : ∀ {p : SectorParams}, 0 <
    p.sectors → (p.coupling = 1 → ∀ (s : SectorState), mean p s = p.critical →
    PreparedOn p (evolve p s 1)) ∧ ((∃ s, ¬UniformOn p s ∧ UniformOn p (evolve
    p s 1)) → p.coupling = 1) :=
  one_step_attainment_characterised

theorem problem_driven_prepared_attainment : ∀ {p : SectorParams}, 0 <
    p.sectors → ∀ (s : SectorState) {t : Nat}, (t : Rat) ≠ 0 → ∃ g, g =
    (p.critical - mean p s) / (t : Rat) ∧ mean p (evolveDriven p g s t) =
    p.critical ∧ variance p (evolveDriven p g s t) = powR (factor p) t * powR
    (factor p) t * variance p s ∧ (p.coupling = 1 → PreparedOn p (evolveDriven
    p g s t)) :=
  driven_prepared_attainment

theorem problem_driven_prepared_iff : ∀ {p : SectorParams}, 0 < p.sectors →
    ∀ (g : Rat) (s : SectorState) (t : Nat),
    PreparedOn p (evolveDriven p g s t) ↔
    mean p s + (t : Rat) * g = p.critical ∧
    (powR (factor p) t = 0 ∨ UniformOn p s) :=
  driven_prepared_iff

theorem problem_variance_evolve_le_of_band : ∀ {p : SectorParams}, 0 < p.sectors →
    0 ≤ p.coupling ∧ p.coupling ≤ 2 →
    ∀ (s : SectorState) (t : Nat),
    variance p (evolve p s t) ≤ variance p s :=
  variance_evolve_le_of_band

theorem problem_stability_band_iff : ∀ {p : SectorParams}, p.sectors = 2 → ((∀
    (s : SectorState), variance p (step p s) ≤ variance p s) ↔ 0 ≤ p.coupling
    ∧ p.coupling ≤ 2) :=
  stability_band_iff

theorem problem_phase_sign_and_overshoot : ∀ {p : SectorParams}, 0 < p.sectors
    → ∀ {s : SectorState}, mean p s = p.critical → (0 ≤ p.coupling ∧
    p.coupling ≤ 1 → ∀ (t i : Nat), (p.critical ≤ s.x i → p.critical ≤ (evolve
    p s t).x i) ∧ (s.x i ≤ p.critical → (evolve p s t).x i ≤ p.critical)) ∧ (1
    < p.coupling → ∀ (i : Nat), p.critical < s.x i → (step p s).x i <
    p.critical) ∧ (p.coupling < 0 → ∀ (i : Nat), p.critical < s.x i → s.x i <
    (step p s).x i) :=
  phase_sign_and_overshoot

theorem problem_falsification_no_go : ∀ {p : SectorParams}, 0 < p.sectors → (∀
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
