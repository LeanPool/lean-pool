/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GalaxyRotationMirage.Admissibility
public import LeanPool.GalaxyRotationMirage.Attainment
public import LeanPool.GalaxyRotationMirage.Basic
public import LeanPool.GalaxyRotationMirage.Evolution
public import LeanPool.GalaxyRotationMirage.Falsification
public import LeanPool.GalaxyRotationMirage.Regimes
meta import LeanPoolLinters.Challenge

/-! # GalaxyRotationMirage exercises

Each exercise gives the complete statement of a registered result.
-/

open LeanPool.GalaxyRotationMirage

challenge_pair

public theorem baryonic_falloff_flatness_condition_challenge :
    ∀ {M r1 r2 : Rat} (_ : 0 < M) (_ : 0 < r1) (_ : r1 < r2),
    baryonicSq M r2 < baryonicSq M r1
      ∧ (∀ x y : Rat,
          gap (baryonicSq M r1) (baryonicSq M r2) x y = 0
            ↔ y - x
              = baryonicSq M r1 - baryonicSq M r2)
      ∧ 0 < baryonicSq M r1 - baryonicSq M r2
      ∧ baryonicSq M r1 - baryonicSq M r2
          = M * (r2 - r1) / (r1 * r2) := baryonic_falloff_flatness_condition

public theorem apparent_mass_mirage_growth_challenge :
    ∀ {M r1 r2 V : Rat} (_ : 0 < M) (_ : 0 < r1) (_ : r1 < r2) (_ : 0 < V),
    apparentMass r2 V / apparentMass r1 V = r2 / r1
      ∧ apparentMass r1 V < apparentMass r2 V
      ∧ apparentMass r1 (baryonicSq M r1) = M
      ∧ apparentMass r2 (baryonicSq M r2) = M
      ∧ periodSq r2 V / periodSq r1 V
          = (r2 / r1) * (r2 / r1)
      ∧ angSq r2 V / angSq r1 V
          = (r1 / r2) * (r1 / r2) := apparent_mass_mirage_growth

public theorem flat_profile_attainment_family_challenge :
    ∀ {V : Rat} {b : Nat → Rat},
    (∀ i : Nat, speedSq (b i) (excessFor V (b i)) = V)
      ∧ (∀ x : Nat → Rat,
          (∀ i : Nat, speedSq (b i) (x i) = V)
            → ∀ i : Nat, x i = excessFor V (b i))
      ∧ (∀ i j : Nat, b i ≤ b j
          → excessFor V (b j) ≤ excessFor V (b i)) := flat_profile_attainment_family

public theorem sector_positivity_threshold_challenge :
    ∀ {b1 b2 V : Rat} (_ : b2 ≤ b1),
    ((0 ≤ excessFor V b1 ∧ 0 ≤ excessFor V b2)
        ↔ b1 ≤ V)
      ∧ excessFor V b2 - excessFor V b1 = b1 - b2
      ∧ budget (excessFor V b1) (excessFor V b2)
          = 2 * V - b1 - b2
      ∧ level b1 b2 (excessFor V b1)
          (excessFor V b2) = V
      ∧ gap b1 b2 (excessFor V b1)
          (excessFor V b2) = 0 := sector_positivity_threshold

public theorem coupled_step_gap_budget_level_challenge :
    ∀ {p q b1 b2 x y : Rat},
    gap b1 b2 (stepX p b1 b2 x y) (stepY q b1 b2 x y)
        = factor p q * gap b1 b2 x y
      ∧ budget (stepX p b1 b2 x y)
          (stepY q b1 b2 x y)
        = budget x y + (p - q) * gap b1 b2 x y
      ∧ level b1 b2 (stepX p b1 b2 x y)
          (stepY q b1 b2 x y)
        = level b1 b2 x y
          + (p - q) / 2 * gap b1 b2 x y
      ∧ (stepX p b1 b2 x y ≠ x
          ↔ p ≠ 0 ∧ gap b1 b2 x y ≠ 0)
      ∧ (stepY q b1 b2 x y ≠ y
          ↔ q ≠ 0 ∧ gap b1 b2 x y ≠ 0) := coupled_step_gap_budget_level

public theorem symmetric_budget_level_invariant_challenge :
    ∀ {p b1 b2 x y : Rat} (_ : 0 < p),
    ∀ n : Nat,
        budget (evolve p p b1 b2 x y n).1
            (evolve p p b1 b2 x y n).2
          = budget x y
        ∧ level b1 b2 (evolve p p b1 b2 x y n).1
            (evolve p p b1 b2 x y n).2
          = level b1 b2 x y
        ∧ gap b1 b2 (evolve p p b1 b2 x y n).1
            (evolve p p b1 b2 x y n).2
          = powR (factor p p) n * gap b1 b2 x y := symmetric_budget_level_invariant

public theorem closed_form_evolution_challenge :
    ∀ {p q b1 b2 x y : Rat} (_ : p + q ≠ 0),
    ∀ n : Nat,
        (evolve p q b1 b2 x y n).1
          = x + p * gap b1 b2 x y
              * (1 - powR (factor p q) n) / (p + q)
        ∧ (evolve p q b1 b2 x y n).2
          = y - q * gap b1 b2 x y
              * (1 - powR (factor p q) n) / (p + q)
        ∧ gap b1 b2 (evolve p q b1 b2 x y n).1
            (evolve p q b1 b2 x y n).2
          = powR (factor p q) n * gap b1 b2 x y
        ∧ budget (evolve p q b1 b2 x y n).1
            (evolve p q b1 b2 x y n).2
          = budget x y + (p - q) * gap b1 b2 x y
              * (1 - powR (factor p q) n) / (p + q) := closed_form_evolution

public theorem flatness_attainment_tolerance_challenge :
    ∀ {p q b1 b2 x y eps : Rat} (_ : 0 < p) (_ : 0 < q) (_ : p + q < 2) (_ : 0 < eps),
    (∃ n : Nat,
        absR (gap b1 b2 (evolve p q b1 b2 x y n).1
            (evolve p q b1 b2 x y n).2) < eps
        ∧ absR ((evolve p q b1 b2 x y n).1
            - limitX p q b1 b2 x y) < eps
        ∧ absR ((evolve p q b1 b2 x y n).2
            - limitY p q b1 b2 x y) < eps)
      ∧ gap b1 b2 (limitX p q b1 b2 x y)
          (limitY p q b1 b2 x y) = 0
      ∧ speedSq b1 (limitX p q b1 b2 x y)
          = limitLevel p q b1 b2 x y
      ∧ speedSq b2 (limitY p q b1 b2 x y)
          = limitLevel p q b1 b2 x y := flatness_attainment_tolerance

public theorem finite_arrival_obstruction_challenge :
    ∀ {p q b1 b2 x y : Rat} {n : Nat},
    (gap b1 b2 (evolve p q b1 b2 x y n).1
          (evolve p q b1 b2 x y n).2 = 0
        ↔ gap b1 b2 x y = 0
          ∨ (factor p q = 0 ∧ 0 < n))
      ∧ (p + q = 1
          → gap b1 b2 (evolve p q b1 b2 x y 1).1
              (evolve p q b1 b2 x y 1).2 = 0)
      ∧ (gap b1 b2 x y = 0
          → ∀ m : Nat, evolve p q b1 b2 x y m = (x, y)) := finite_arrival_obstruction

public theorem driven_level_attainment_challenge :
    ∀ {b1 b2 x y target : Rat},
    gap b1 b2 (x + (target - level b1 b2 x y))
          (y + (target - level b1 b2 x y))
        = gap b1 b2 x y
      ∧ level b1 b2 (x + (target - level b1 b2 x y))
          (y + (target - level b1 b2 x y)) = target
      ∧ (∀ d : Rat,
          level b1 b2 (x + d) (y + d) = target
            → d = target - level b1 b2 x y)
      ∧ budget (x + (target - level b1 b2 x y))
          (y + (target - level b1 b2 x y))
        = budget x y
          + 2 * (target - level b1 b2 x y) := driven_level_attainment

public theorem gain_regimes_challenge :
    ∀ {p q b1 b2 x y : Rat} (_ : gap b1 b2 x y ≠ 0),
    (p + q = 1
        → gap b1 b2 (evolve p q b1 b2 x y 1).1
            (evolve p q b1 b2 x y 1).2 = 0)
      ∧ (1 < p + q
          → gap b1 b2 (stepX p b1 b2 x y)
              (stepY q b1 b2 x y)
              * gap b1 b2 x y < 0)
      ∧ (p + q = 2
          → gap b1 b2 (evolve p q b1 b2 x y 1).1
              (evolve p q b1 b2 x y 1).2
            = - gap b1 b2 x y)
      ∧ (2 < p + q
          → absR (gap b1 b2 x y)
            < absR (gap b1 b2
                (evolve p q b1 b2 x y 1).1
                (evolve p q b1 b2 x y 1).2))
      ∧ (p = 0 → ∀ n : Nat,
          (evolve p q b1 b2 x y n).1 = x)
      ∧ (q = 0 → ∀ n : Nat,
          (evolve p q b1 b2 x y n).2 = y)
      ∧ (p = 0 ∧ q = 0 → ∀ n : Nat,
          evolve p q b1 b2 x y n = (x, y)) := gain_regimes

public theorem lensing_discrimination_challenge :
    ∀ {r b x k : Rat} (_ : 0 < r) (_ : 0 ≤ b) (_ : 0 < x) (_ : 0 ≤ k) (_ : k ≤ 1),
    lensApparent r b x k ≤ dynApparent r b x
      ∧ dynApparent r b x - lensApparent r b x k
          = r * (1 - k) * x
      ∧ (lensApparent r b x k = dynApparent r b x
          ↔ k = 1)
      ∧ (k = 0 → lensApparent r b x k = r * b)
      ∧ (k < 1
          → lensApparent r b x k < dynApparent r b x) := lensing_discrimination

public theorem real_mass_obstruction_challenge :
    ∀ {r V M1 M2 : Rat} (_ : 0 < r) (_ : M1 ≠ M2),
    speedSq (baryonicSq M1 r)
          (excessFor V (baryonicSq M1 r)) = V
      ∧ speedSq (baryonicSq M2 r)
          (excessFor V (baryonicSq M2 r)) = V
      ∧ excessFor V (baryonicSq M1 r)
          ≠ excessFor V (baryonicSq M2 r)
      ∧ dynApparent r (baryonicSq M1 r)
            (excessFor V (baryonicSq M1 r))
          = dynApparent r (baryonicSq M2 r)
              (excessFor V (baryonicSq M2 r))
      ∧ (∀ b x : Rat,
          lensApparent r b x 1 = dynApparent r b x) := real_mass_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {p q b1 b2 x y r1 r2 V : Rat} (_ : 0 < p) (_ : 0 < q) (_ : p + q < 1)
    (_ : gap b1 b2 x y ≠ 0) (_ : 0 < r1) (_ : r1 < r2) (_ : 0 < V),
    absR (gap b1 b2 (evolve p q b1 b2 x y 1).1
          (evolve p q b1 b2 x y 1).2)
        < absR (gap b1 b2 x y)
      ∧ 0 ≤ gap b1 b2 (stepX p b1 b2 x y)
            (stepY q b1 b2 x y) * gap b1 b2 x y
      ∧ (∀ n : Nat,
          gap b1 b2 (evolve p q b1 b2 x y n).1
              (evolve p q b1 b2 x y n).2 ≠ 0)
      ∧ apparentMass r2 V / apparentMass r1 V
          = r2 / r1
      ∧ apparentMass r1 V < apparentMass r2 V := falsification_kill_criteria

public theorem capstone_galaxy_rotation_mirage_challenge :
    ∀ {M r1 r2 p q x y k eps V : Rat} (_ : 0 < M) (_ : 0 < r1) (_ : r1 < r2)
    (_ : 0 < p) (_ : 0 < q) (_ : p + q < 2) (_ : 0 < eps)
    (_ : 0 < V) (_ : k < 1) (_ : 0 < excessFor V (baryonicSq M r2)),
    baryonicSq M r2 < baryonicSq M r1
      ∧ (∀ n : Nat,
          gap (baryonicSq M r1) (baryonicSq M r2)
              (evolve p q (baryonicSq M r1)
                (baryonicSq M r2) x y n).1
              (evolve p q (baryonicSq M r1)
                (baryonicSq M r2) x y n).2
            = powR (factor p q) n
              * gap (baryonicSq M r1)
                  (baryonicSq M r2) x y)
      ∧ (∃ n : Nat,
          absR (gap (baryonicSq M r1)
              (baryonicSq M r2)
              (evolve p q (baryonicSq M r1)
                (baryonicSq M r2) x y n).1
              (evolve p q (baryonicSq M r1)
                (baryonicSq M r2) x y n).2) < eps)
      ∧ apparentMass r2 V / apparentMass r1 V
          = r2 / r1
      ∧ lensApparent r2 (baryonicSq M r2)
            (excessFor V (baryonicSq M r2)) k
          < dynApparent r2 (baryonicSq M r2)
              (excessFor V (baryonicSq M r2)) := capstone_galaxy_rotation_mirage


public theorem negative_excess_of_limit_below_challenge :
    ∀ {p q b1 b2 x y : Rat}, 0 < p → 0 < q → p + q < 2 →
      (limitLevel p q b1 b2 x y < b1 → ∃ n, (evolve p q b1 b2 x y n).1 < 0) ∧
        (limitLevel p q b1 b2 x y < b2 → ∃ n, (evolve p q b1 b2 x y n).2 < 0) :=
  negative_excess_of_limit_below

public theorem stable_nonnegative_excess_iff_challenge :
    ∀ {p q b1 b2 x y : Rat}, 0 < p → 0 < q → p + q < 2 →
      ((∀ n : Nat, 0 ≤ (evolve p q b1 b2 x y n).1 ∧ 0 ≤ (evolve p q b1 b2 x y n).2) ↔
        (0 ≤ x ∧ 0 ≤ y) ∧ (0 ≤ stepX p b1 b2 x y ∧ 0 ≤ stepY q b1 b2 x y) ∧
          (b1 ≤ limitLevel p q b1 b2 x y ∧ b2 ≤ limitLevel p q b1 b2 x y)) :=
  stable_nonnegative_excess_iff

public theorem nonoscillatory_nonnegative_excess_iff_challenge :
    ∀ {p q b1 b2 x y : Rat}, 0 < p → 0 < q → p + q ≤ 1 → 0 ≤ x → 0 ≤ y →
      ((∀ n : Nat, 0 ≤ (evolve p q b1 b2 x y n).1 ∧ 0 ≤ (evolve p q b1 b2 x y n).2) ↔
        b1 ≤ limitLevel p q b1 b2 x y ∧ b2 ≤ limitLevel p q b1 b2 x y) :=
  nonoscillatory_nonnegative_excess_iff
