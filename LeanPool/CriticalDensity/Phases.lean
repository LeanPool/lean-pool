/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalDensity.Feasibility

/-!
# Phase classification at the compensation boundary

Relative to a declared total `S0 > 0`, a density is in
exactly one of five phases: negative (impossible as a
density), empty, interior, saturated (the boundary), or
infeasible (above the boundary). Inside the sector, the
quarter thresholds `S0/4`, `S0/2`, `3*S0/4` partition the
feasible interval into four bands; these are occupancy
thresholds of the declared total, not physical phase
transitions, and no claim about matter phases is made.
The stability band of PreparedStability (concavity between
about `177.56` and `544.44` in its own variables) is a
different classification and is not restated here.
-/

namespace LeanPool.CriticalDensity

public section

/-- Phase of a density relative to a declared total. -/
inductive Phase where
  | negative
  | empty
  | interior
  | saturated
  | infeasible
deriving DecidableEq, Repr

/-- Classifier: compares `rho` against `0` and `S0` only. -/
@[expose] def classify (S0 rho : Rat) : Phase :=
  if rho < 0 then .negative
  else if rho = 0 then .empty
  else if rho < S0 then .interior
  else if rho = S0 then .saturated
  else .infeasible

theorem classify_negative {S0 rho : Rat} (h : rho < 0) :
    classify S0 rho = .negative := by
  unfold classify; simp [h]

theorem classify_empty {S0 rho : Rat} (h : rho = 0) :
    classify S0 rho = .empty := by
  subst h
  unfold classify
  simp

theorem classify_interior {S0 rho : Rat}
    (h0 : 0 < rho) (h : rho < S0) :
    classify S0 rho = .interior := by
  unfold classify
  simp [h, show ¬ rho < 0 by grind, show rho ≠ 0 by grind]

theorem classify_saturated {S0 rho : Rat}
    (hS : 0 < S0) (h : rho = S0) :
    classify S0 rho = .saturated := by
  subst h
  unfold classify
  simp [show ¬ rho < 0 by grind, show rho ≠ 0 by grind]

theorem classify_infeasible {S0 rho : Rat} (h : S0 < rho)
    (h0 : 0 < rho) :
    classify S0 rho = .infeasible := by
  unfold classify
  simp [show ¬ rho < 0 by grind, show rho ≠ 0 by grind,
    show ¬ rho < S0 by grind, show rho ≠ S0 by grind]

/-- Main: phase classification is exact. At positive
declared total, each phase holds exactly under its
defining inequalities, the five phases are exhaustive, and
feasibility is exactly empty, interior, or saturated. -/
theorem phase_classification {S0 rho : Rat} (hS : 0 < S0) :
    (classify S0 rho = .negative ↔ rho < 0) ∧
    (classify S0 rho = .empty ↔ rho = 0) ∧
    (classify S0 rho = .interior ↔ 0 < rho ∧ rho < S0) ∧
    (classify S0 rho = .saturated ↔ rho = S0) ∧
    (classify S0 rho = .infeasible ↔ S0 < rho) ∧
    ((∃ p, Prepared S0 rho p) ↔
      classify S0 rho = .empty ∨ classify S0 rho = .interior ∨
      classify S0 rho = .saturated) := by
  have hcases : rho < 0 ∨ rho = 0 ∨ (0 < rho ∧ rho < S0) ∨
      rho = S0 ∨ S0 < rho := by grind
  rcases hcases with h | h | ⟨h0, h⟩ | h | h
  · rw [classify_negative h]
    refine ⟨⟨fun _ => h, fun _ => rfl⟩, ⟨fun hc => Phase.noConfusion hc,
      fun he => by grind⟩, ⟨fun hc => Phase.noConfusion hc,
      fun he => by grind⟩, ⟨fun hc => Phase.noConfusion hc,
      fun he => by grind⟩, ⟨fun hc => Phase.noConfusion hc,
      fun he => by grind⟩, ?_⟩
    constructor
    · intro hcon
      have := (feasibility_characterization.mp hcon).1
      grind
    · rintro (hc | hc | hc) <;> cases hc
  · rw [classify_empty h]
    refine ⟨⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun _ => h, fun _ => rfl⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩, ?_⟩
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      exact feasibility_characterization.mpr ⟨by grind, by grind⟩
  · rw [classify_interior h0 h]
    refine ⟨⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun _ => ⟨h0, h⟩, fun _ => rfl⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩, ?_⟩
    constructor
    · intro _
      exact Or.inr (Or.inl rfl)
    · intro _
      exact feasibility_characterization.mpr ⟨by grind, by grind⟩
  · rw [classify_saturated hS h]
    refine ⟨⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun _ => h, fun _ => rfl⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩, ?_⟩
    constructor
    · intro _
      exact Or.inr (Or.inr rfl)
    · intro _
      exact feasibility_characterization.mpr ⟨by grind, by grind⟩
  · rw [classify_infeasible h (by grind)]
    refine ⟨⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun hc => Phase.noConfusion hc, fun he => by grind⟩,
      ⟨fun _ => h, fun _ => rfl⟩, ?_⟩
    constructor
    · intro hcon
      have hle := (feasibility_characterization.mp hcon).2
      grind
    · rintro (hc | hc | hc) <;> cases hc

/-- Trichotomy at the boundary for nonnegative densities:
strictly inside, exactly saturated, or infeasible. -/
theorem boundary_trichotomy {S0 rho : Rat} (_h0 : 0 ≤ rho) :
    (rho < S0 ∧ 0 < headroom S0 rho) ∨
    (rho = S0 ∧ headroom S0 rho = 0) ∨
    (S0 < rho ∧ headroom S0 rho < 0) := by
  unfold headroom
  by_cases h1 : rho < S0
  · exact Or.inl ⟨h1, by grind⟩
  · by_cases h2 : rho = S0
    · exact Or.inr (Or.inl ⟨h2, by grind⟩)
    · exact Or.inr (Or.inr ⟨by grind, by grind⟩)

/-- Quarter thresholds are strictly ordered inside a
positive declared total, and each is itself feasible with
the complementary compensation. -/
theorem quarter_thresholds_ordered {S0 : Rat} (hS : 0 < S0) :
    0 < S0 / 4 ∧ S0 / 4 < S0 / 2 ∧ S0 / 2 < 3 * S0 / 4 ∧
    3 * S0 / 4 < S0 ∧
    Prepared S0 (S0 / 4) (3 * S0 / 4) ∧
    Prepared S0 (S0 / 2) (S0 / 2) ∧
    Prepared S0 (3 * S0 / 4) (S0 / 4) := by
  refine ⟨by grind, by grind, by grind, by grind,
    ⟨by grind, by grind, by grind⟩,
    ⟨by grind, by grind, by grind⟩,
    ⟨by grind, by grind, by grind⟩⟩

/-- Main: quarter-band partition. Every feasible density
lies in exactly one of the four quarter bands (with the
saturated endpoint closing the last band), band membership
is exactly an occupancy threshold, and crossing a band
boundary is exactly crossing the corresponding occupancy. -/
theorem quarter_band_partition {S0 rho : Rat} (hS : 0 < S0)
    (_h0 : 0 ≤ rho) (hle : rho ≤ S0) :
    (rho < S0 / 4 ∨ (S0 / 4 ≤ rho ∧ rho < S0 / 2) ∨
      (S0 / 2 ≤ rho ∧ rho < 3 * S0 / 4) ∨
      (3 * S0 / 4 ≤ rho ∧ rho ≤ S0)) ∧
    (rho < S0 / 4 ↔ occupancy S0 rho < 1 / 4) ∧
    (rho < S0 / 2 ↔ occupancy S0 rho < 1 / 2) ∧
    (3 * S0 / 4 ≤ rho ↔ 3 / 4 ≤ occupancy S0 rho) ∧
    (S0 / 2 ≤ rho ↔ headroom S0 rho ≤ rho) := by
  unfold occupancy headroom
  refine ⟨by grind, ?_, ?_, ?_, by grind⟩
  · constructor
    · intro h
      exact div_lt_div_of_cross_lt hS (by grind) (by grind)
    · intro h
      have hc := (div_lt_div_iff_pos hS
        (show (0 : Rat) < 4 by grind)).mp h
      grind
  · constructor
    · intro h
      exact div_lt_div_of_cross_lt hS (by grind) (by grind)
    · intro h
      have hc := (div_lt_div_iff_pos hS
        (show (0 : Rat) < 2 by grind)).mp h
      grind
  · constructor
    · intro h
      exact div_le_div_of_cross (by grind) hS (by grind)
    · intro h
      have := cross_le_of_div_le (by grind) hS h
      grind

/-- Half occupancy is the self-compensated point:
density equals compensation exactly at `S0 / 2`. -/
theorem half_occupancy_iff {S0 rho p : Rat}
    (h : Prepared S0 rho p) :
    rho = p ↔ rho = S0 / 2 := by
  have hs := h.2.2
  constructor <;> intro he <;> grind

theorem density_dominates_iff {S0 rho p : Rat}
    (h : Prepared S0 rho p) :
    p < rho ↔ S0 / 2 < rho := by
  have hs := h.2.2
  constructor <;> intro he <;> grind

theorem compensation_dominates_iff {S0 rho p : Rat}
    (h : Prepared S0 rho p) :
    rho < p ↔ rho < S0 / 2 := by
  have hs := h.2.2
  constructor <;> intro he <;> grind

/-- Phase is monotone in density: raising `rho` never moves
to an earlier phase, in the order negative, empty,
interior, saturated, infeasible. Stated as threshold
preservation, which is the usable form. -/
theorem phase_thresholds_monotone {S0 rho sigma : Rat}
    (h : rho ≤ sigma) :
    (S0 < rho → S0 < sigma) ∧ (rho = S0 → S0 ≤ sigma) ∧
    (0 < rho → 0 < sigma) ∧ (sigma < 0 → rho < 0) ∧
    (sigma ≤ S0 → rho ≤ S0) := by
  refine ⟨fun he => by grind, fun he => by grind,
    fun he => by grind, fun he => by grind, fun he => by grind⟩

/-- Phase is antitone in the declared total: raising `S0`
can only move a fixed density away from infeasibility. -/
theorem phase_total_antitone {S0 T rho : Rat} (h : S0 ≤ T) :
    (T < rho → S0 < rho) ∧ (rho ≤ S0 → rho ≤ T) ∧
    (rho < S0 → rho < T ∨ rho = T) ∧
    (headroom S0 rho ≤ headroom T rho) := by
  unfold headroom
  refine ⟨fun he => by grind, fun he => by grind,
    fun he => by grind, by grind⟩

/-- The saturated phase is a single point: densities within
`eps` of the boundary on the feasible side have headroom
at most `eps`, and conversely. -/
theorem near_boundary_iff {S0 rho eps : Rat} (_hle : rho ≤ S0) :
    headroom S0 rho ≤ eps ↔ S0 - eps ≤ rho := by
  unfold headroom
  constructor <;> intro h <;> grind

theorem near_boundary_band {S0 eps rho : Rat} (_hS : 0 < S0)
    (_heps : 0 ≤ eps) (hepsS : eps ≤ S0)
    (h : S0 - eps ≤ rho) (hle : rho ≤ S0) :
    0 ≤ headroom S0 rho ∧ headroom S0 rho ≤ eps ∧
    ∃ p, Prepared S0 rho p ∧ p ≤ eps := by
  refine ⟨by unfold headroom; grind,
    (near_boundary_iff hle).mpr h, S0 - rho, ?_, by grind⟩
  exact ⟨by grind, by grind, by grind⟩

end

end LeanPool.CriticalDensity
