/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.CriticalDensity.Basic
public import LeanPool.CriticalDensity.Feasibility
public import LeanPool.CriticalDensity.Phases
public import LeanPool.CriticalDensity.Stepping
public import LeanPool.CriticalDensity.Aggregate
public import LeanPool.CriticalDensity.Readout

namespace LeanPool.CriticalDensity

challenge_pair

theorem feasibility_characterization_challenge {S0 rho : Rat} :
    (∃ p, Prepared S0 rho p) ↔ 0 ≤ rho ∧ rho ≤ S0 := feasibility_characterization

theorem compensation_unique_challenge {S0 rho p q : Rat}
    (hp : Prepared S0 rho p) (hq : Prepared S0 rho q) :
    p = q ∧ p = headroom S0 rho := compensation_unique hp hq

theorem parametrization_challenge {S0 : Rat} (hS : 0 ≤ S0) :
    (∀ t, 0 ≤ t → t ≤ 1 →
      Prepared S0 (t * S0) ((1 - t) * S0)) ∧
    (0 < S0 → ∀ rho p, Prepared S0 rho p →
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ rho = t * S0 ∧ p = (1 - t) * S0) := parametrization hS

theorem convex_prepared_challenge {S0 rho p sigma q t : Rat}
    (h : Prepared S0 rho p) (h' : Prepared S0 sigma q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Prepared S0 (t * rho + (1 - t) * sigma)
      (t * p + (1 - t) * q) ∧
    Prepared S0 ((rho + sigma) / 2) ((p + q) / 2) ∧
    headroom S0 ((rho + sigma) / 2) =
      (headroom S0 rho + headroom S0 sigma) / 2 := convex_prepared h h' ht0 ht1

theorem nested_sectors_challenge {S0 T rho p : Rat} (h : Prepared S0 rho p) :
    (S0 ≤ T → Prepared T rho (p + (T - S0))) ∧
    (T < rho → ¬ ∃ q, Prepared T rho q) ∧
    (Prepared T rho p → T = S0) := nested_sectors h

theorem perturbation_tolerance_challenge {S0 rho delta : Rat} :
    (rho + delta ≤ S0 ↔ delta ≤ headroom S0 rho) ∧
    (rho + headroom S0 rho = S0) ∧
    (headroom S0 rho < delta → S0 < rho + delta) ∧
    (delta ≤ headroom S0 rho →
      headroom S0 (rho + delta) = headroom S0 rho - delta) := perturbation_tolerance

theorem phase_classification_challenge {S0 rho : Rat} (hS : 0 < S0) :
    (classify S0 rho = .negative ↔ rho < 0) ∧
    (classify S0 rho = .empty ↔ rho = 0) ∧
    (classify S0 rho = .interior ↔ 0 < rho ∧ rho < S0) ∧
    (classify S0 rho = .saturated ↔ rho = S0) ∧
    (classify S0 rho = .infeasible ↔ S0 < rho) ∧
    ((∃ p, Prepared S0 rho p) ↔
      classify S0 rho = .empty ∨ classify S0 rho = .interior ∨
      classify S0 rho = .saturated) := phase_classification hS

theorem quarter_band_partition_challenge {S0 rho : Rat} (hS : 0 < S0)
    (_h0 : 0 ≤ rho) (hle : rho ≤ S0) :
    (rho < S0 / 4 ∨ (S0 / 4 ≤ rho ∧ rho < S0 / 2) ∨
      (S0 / 2 ≤ rho ∧ rho < 3 * S0 / 4) ∨
      (3 * S0 / 4 ≤ rho ∧ rho ≤ S0)) ∧
    (rho < S0 / 4 ↔ occupancy S0 rho < 1 / 4) ∧
    (rho < S0 / 2 ↔ occupancy S0 rho < 1 / 2) ∧
    (3 * S0 / 4 ≤ rho ↔ 3 / 4 ≤ occupancy S0 rho) ∧
    (S0 / 2 ≤ rho ↔ headroom S0 rho ≤ rho) := quarter_band_partition hS _h0 hle

theorem compensation_law_challenge {S0 rho p delta : Rat}
    (h : Prepared S0 rho p) :
    Prepared S0 (rho + delta) (p - delta) ↔
      0 ≤ rho + delta ∧ delta ≤ p := compensation_law h

theorem minimal_step_challenge {S0 rho : Rat} (_h : S0 < rho) (h0 : 0 ≤ rho) :
    (∀ T, (∃ q, Prepared T rho q) → rho - S0 ≤ T - S0) ∧
    Prepared rho rho 0 ∧
    (∀ p, 0 ≤ p → Prepared (rho + p) rho p) ∧
    (∀ T p, Prepared T rho p → T = rho + p ∧ rho - S0 ≤ T - S0) := minimal_step _h h0

theorem crossing_time_challenge {S0 rho0 r : Rat}
    (h : rho0 < S0) (hr : 0 < r) :
    0 < (S0 - rho0) / r ∧
    rho0 + r * ((S0 - rho0) / r) = S0 ∧
    (∀ t, t < (S0 - rho0) / r → rho0 + r * t < S0) ∧
    (∀ t, (S0 - rho0) / r < t → S0 < rho0 + r * t) ∧
    (∀ t, rho0 + r * t = S0 → t = (S0 - rho0) / r) := crossing_time h hr

theorem aggregate_feasibility_challenge {S0 : Rat} {xs : List Rat} :
    ((∀ x ∈ xs, 0 ≤ x ∧ x ≤ S0) →
      siteSum xs ≤ (xs.length : Rat) * S0 ∧
      0 ≤ totalCompensation S0 xs) ∧
    ((xs.length : Rat) * S0 < siteSum xs →
      ∃ x ∈ xs, S0 < x) := aggregate_feasibility

theorem aggregate_saturation_rigidity_challenge {S0 : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, x ≤ S0)
    (hsat : siteSum xs = (xs.length : Rat) * S0) :
    ∀ x ∈ xs, x = S0 := aggregate_saturation_rigidity h hsat

theorem occupancy_odds_inversion_challenge {S0 rho : Rat}
    (hS : 0 < S0) (h0 : 0 ≤ rho) (h : rho < S0) :
    0 ≤ occupancy S0 rho ∧ occupancy S0 rho < 1 ∧
    0 ≤ odds S0 rho ∧
    occupancy S0 rho = odds S0 rho / (1 + odds S0 rho) ∧
    rho = S0 * odds S0 rho / (1 + odds S0 rho) ∧
    (odds S0 rho = 1 ↔ rho = S0 / 2) ∧
    (odds S0 rho < 1 ↔ rho < S0 / 2) := occupancy_odds_inversion hS h0 h

theorem identifiability_fence_challenge :
    (¬ ∃ f : Rat → Rat, ∀ S0 rho, 0 ≤ rho → rho ≤ S0 →
      f rho = S0) ∧
    (¬ ∃ f : Rat → Rat, ∀ S0 p, 0 ≤ p → p ≤ S0 →
      f p = S0) ∧
    (∀ S0 rho p, Prepared S0 rho p → rho + p = S0) ∧
    (∀ S0 rho, 0 < S0 → 0 < rho →
      S0 = rho / occupancy S0 rho) := identifiability_fence

theorem signed_amplitude_threshold_challenge {b a : Rat} (hb : 0 ≤ b) :
    (a * a ≤ b * b ↔ absRat a ≤ b) ∧
    (a * a = b * b ↔ absRat a = b) ∧
    (∀ c, c * c = 177 → 13 < absRat c ∧ absRat c < 14) ∧
    (∀ c, c * c = 545 → 23 < absRat c ∧ absRat c < 24) ∧
    (∀ c, c * c = 361 → absRat c = 19) := signed_amplitude_threshold hb

theorem critical_density_capstone_challenge :
    (∀ S0 rho, (∃ p, Prepared S0 rho p) ↔ 0 ≤ rho ∧ rho ≤ S0) ∧
    (∀ S0 rho p q, Prepared S0 rho p → Prepared S0 rho q →
      p = q ∧ p = headroom S0 rho) ∧
    (∀ S0 rho, S0 < rho → 0 ≤ rho →
      (∀ T, (∃ q, Prepared T rho q) → rho - S0 ≤ T - S0) ∧
      Prepared rho rho 0) ∧
    (∀ S0 rho, 0 < S0 → 0 ≤ rho → rho < S0 →
      occupancy S0 rho = odds S0 rho / (1 + odds S0 rho)) ∧
    (¬ ∃ f : Rat → Rat, ∀ S0 rho, 0 ≤ rho → rho ≤ S0 →
      f rho = S0) ∧
    (∀ rho, 0 ≤ rho → ∃ S0 p, Prepared S0 rho p) ∧
    (∀ S0, ∃ rho, S0 < rho ∧ ¬ ∃ p, Prepared S0 rho p) := critical_density_capstone

end LeanPool.CriticalDensity
