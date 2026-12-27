/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DefectBoundState.Basic
public import LeanPool.DefectBoundState.Eigen
public import LeanPool.DefectBoundState.Existence
public import LeanPool.DefectBoundState.Falsification
public import LeanPool.DefectBoundState.Localization

challenge_pair

open LeanPool.DefectBoundState

public theorem geometric_sum_closed_challenge :
    ∀ q : Rat, ∀ n : Nat,
      (1 - q) * geomSum q n = 1 - q ^ n
        ∧ (q ≠ 1 →
            geomSum q n = (1 - q ^ n) / (1 - q))
        ∧ (0 ≤ q → q < 1 →
            1 ≤ geomSum q (n + 1)
              ∧ geomSum q n ≤ 1 / (1 - q))
        ∧ (∀ m : Nat,
            geomSum q (n + m)
              = geomSum q n + q ^ n * geomSum q m) :=
  geometric_sum_closed

public theorem bulk_ansatz_iff_challenge :
    ∀ a t E A r : Rat, A ≠ 0 → r ≠ 0 →
      (bulkHolds a t E A r
        ↔ E = bulkEnergy a t r) :=
  bulk_ansatz_iff

public theorem defect_ansatz_iff_challenge :
    ∀ a d s E A r : Rat, A ≠ 0 →
      (defectHolds a d s E A r
        ↔ E = defectEnergy a d s r) :=
  defect_ansatz_iff

public theorem bound_mode_characterization_challenge :
    ∀ a d s t E A r : Rat, t ≠ 0 →
      (IsBoundMode a d s t E A r
        ↔ A ≠ 0 ∧ -1 < r ∧ r < 1 ∧ r ≠ 0
          ∧ E = defectEnergy a d s r
          ∧ defectRelation d s t r) :=
  bound_mode_characterization

public theorem no_bound_in_band_challenge :
    ∀ a d s t E A r : Rat, 0 < t →
      IsBoundMode a d s t E A r →
      (E < a - 2 * t ∨ a + 2 * t < E)
        ∧ (0 < r → E < a - 2 * t)
        ∧ (r < 0 → a + 2 * t < E) :=
  no_bound_in_band

public theorem pure_onsite_explicit_challenge :
    ∀ a d t : Rat, 0 < t → (d < -t ∨ t < d) →
      IsBoundMode a d t t (a + d + t * t / d) 1 (-t / d)
        ∧ defectRelation d t t (-t / d)
        ∧ (a + d + t * t / d)
            = defectEnergy a d t (-t / d) :=
  pure_onsite_explicit

public theorem pure_onsite_existence_iff_challenge :
    ∀ a d t : Rat, 0 < t →
      ((∃ E A r : Rat, IsBoundMode a d t t E A r)
        ↔ (d < -t ∨ t < d)) :=
  pure_onsite_existence_iff

public theorem sign_regimes_challenge :
    ∀ a d t E A r : Rat, 0 < t →
      IsBoundMode a d t t E A r →
      (t < d → -1 < r ∧ r < 0 ∧ a + 2 * t < E)
        ∧ (d < -t → 0 < r ∧ r < 1 ∧ E < a - 2 * t)
        ∧ (0 < d → r < 0)
        ∧ (d < 0 → 0 < r) :=
  sign_regimes

public theorem no_bound_weak_defect_challenge :
    ∀ a d t : Rat, 0 < t → -t ≤ d → d ≤ t →
      (¬ ∃ E A r : Rat, IsBoundMode a d t t E A r)
        ∧ (d = t → -t / d = -1
            ∧ bulkEnergy a t (-t / d) = a + 2 * t)
        ∧ (d = -t → -t / d = 1
            ∧ bulkEnergy a t (-t / d) = a - 2 * t) :=
  no_bound_weak_defect

public theorem pure_onsite_uniqueness_challenge :
    ∀ a d t E₁ A₁ r₁ E₂ A₂ r₂ : Rat, 0 < t →
      IsBoundMode a d t t E₁ A₁ r₁ →
      IsBoundMode a d t t E₂ A₂ r₂ →
      r₁ = r₂ ∧ E₁ = E₂
        ∧ r₁ = -t / d
        ∧ E₁ = a + d + t * t / d  :=
  pure_onsite_uniqueness

public theorem stiffness_only_characterization_challenge :
    ∀ a s t : Rat, 0 < t →
      (∀ E A r : Rat, IsBoundMode a 0 s t E A r →
          2 * t < s ∧ r * r = t / (s - t)
            ∧ E = a - s * r)
        ∧ (∀ r : Rat, -1 < r → r < 1 → r ≠ 0 →
            defectRelation 0 s t r →
            IsBoundMode a 0 s t (a - s * r) 1 r)
        ∧ (s ≤ 2 * t →
            ¬ ∃ E A r : Rat, IsBoundMode a 0 s t E A r) :=
  stiffness_only_characterization

public theorem normalization_total_challenge :
    ∀ A r : Rat, A ≠ 0 → -1 < r → r < 1 →
      ∀ N : Nat,
        energyWithin A r N + energyTail A r N
            = totalEnergy A r
          ∧ energyTail A r N / totalEnergy A r
            = (r * r) ^ N
          ∧ energyWithin A r N / totalEnergy A r
            = 1 - (r * r) ^ N
          ∧ 0 < totalEnergy A r  :=
  normalization_total

public theorem energy_tail_suppression_challenge :
    ∀ A r : Rat, A ≠ 0 → -1 < r → r < 1 → r ≠ 0 →
      ∀ N : Nat,
        energyTail A r N
            = (r * r) ^ N * totalEnergy A r
          ∧ energyTail A r (N + 1)
            = (r * r) * energyTail A r N
          ∧ (r * r) ^ N
            ≤ 1 / (1 + (N : Rat)
                * ((1 - r * r) / (r * r)))
          ∧ (r * r ≤ 1 / 2 →
              (r * r) ^ N ≤ 1 / ((N : Rat) + 1)) :=
  energy_tail_suppression

public theorem localization_mean_bound_challenge :
    ∀ r : Rat, -1 < r → r < 1 → ∀ N : Nat,
      0 ≤ finiteMean (r * r) (N + 1)
        ∧ finiteMean (r * r) (N + 1)
            ≤ (r * r) / (1 - r * r)
        ∧ (∀ d t : Rat, d ≠ 0 → r = -t / d →
            (r * r) / (1 - r * r)
              = (t * t) / (d * d - t * t)) :=
  localization_mean_bound

public theorem defect_weight_ipr_challenge :
    ∀ A r : Rat, A ≠ 0 → -1 < r → r < 1 → r ≠ 0 →
      (A * A) / totalEnergy A r = defectWeight r
        ∧ totalFourth A r
            / (totalEnergy A r * totalEnergy A r)
          = ipr r
        ∧ 0 < ipr r ∧ ipr r < 1
        ∧ 0 < defectWeight r ∧ defectWeight r < 1
        ∧ ipr r = defectWeight r / (1 + r * r) :=
  defect_weight_ipr

public theorem falsification_kill_criteria_challenge :
    ∀ a d t : Rat, 0 < t →
      (∀ E A r : Rat, IsBoundMode a d t t E A r →
          (d < -t ∨ t < d)
            ∧ ¬ (a - 2 * t ≤ E ∧ E ≤ a + 2 * t)
            ∧ (0 < d → r < 0)
            ∧ (d < 0 → 0 < r)
            ∧ ansatz A r 2 * ansatz A r 0
              = ansatz A r 1 * ansatz A r 1)
        ∧ (-t ≤ d → d ≤ t →
            ¬ ∃ E A r : Rat, IsBoundMode a d t t E A r)
        ∧ (∀ r : Rat, -1 < r → r < 1 → r ≠ 0 →
            ∃ d' E : Rat,
              IsBoundMode a d' t t E 1 r ∧ d' = -t / r)
        ∧ (∀ E₁ A₁ r₁ E₂ A₂ r₂ : Rat,
            IsBoundMode a d t t E₁ A₁ r₁ →
            IsBoundMode a d t t E₂ A₂ r₂ →
            r₁ = r₂ ∧ E₁ = E₂) :=
  falsification_kill_criteria

public theorem capstone_defect_bound_state_challenge :
    ∀ a d t : Rat, 0 < t →
      ((∃ E A r : Rat, IsBoundMode a d t t E A r)
          ↔ (d < -t ∨ t < d))
        ∧ (t < d →
            IsBoundMode a d t t (a + d + t * t / d) 1
                (-t / d)
              ∧ a + 2 * t < a + d + t * t / d)
        ∧ (d < -t →
            IsBoundMode a d t t (a + d + t * t / d) 1
                (-t / d)
              ∧ a + d + t * t / d < a - 2 * t)
        ∧ (∀ A r : Rat, A ≠ 0 → -1 < r → r < 1 →
            ∀ N : Nat,
              energyWithin A r N + energyTail A r N
                  = totalEnergy A r
                ∧ energyTail A r N / totalEnergy A r
                  = (r * r) ^ N
                ∧ finiteMean (r * r) (N + 1)
                  ≤ (r * r) / (1 - r * r))
        ∧ (∀ r : Rat, -1 < r → r < 1 → r ≠ 0 →
            ∃ d' E : Rat,
              IsBoundMode a d' t t E 1 r ∧ d' = -t / r) :=
  capstone_defect_bound_state
