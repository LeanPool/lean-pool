/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BubbleNucleationBarrier.Attainment
public import LeanPool.BubbleNucleationBarrier.Basic
public import LeanPool.BubbleNucleationBarrier.Collapse
public import LeanPool.BubbleNucleationBarrier.Evolution
public import LeanPool.BubbleNucleationBarrier.Falsification
public import LeanPool.BubbleNucleationBarrier.Regimes
meta import LeanPoolLinters.Challenge

/-! # BubbleNucleationBarrier exercises

Each exercise gives the complete statement of a registered result.
-/

open LeanPool.BubbleNucleationBarrier

challenge_pair

public theorem known_nucleation_relations_challenge :
    ∀ {a b R : Rat} (_ : 0 < a) (_ : 0 < b),
      freeEnergy a b R = R * R * (b - a * R)
      ∧ slope a b R = -R * growth a b R
      ∧ growth a b (critRadius a b) = 0
      ∧ slope a b (critRadius a b) = 0
      ∧ freeEnergy a b (zeroRadius a b) = 0
      ∧ 0 < critRadius a b
      ∧ critRadius a b < zeroRadius a b
      ∧ 3 * critRadius a b = 2 * zeroRadius a b
      ∧ barrier a b = 4 * (b * b * b) / (27 * (a * a))
      ∧ 0 < barrier a b := known_nucleation_relations

public theorem barrier_is_maximum_on_nonneg_radius_challenge :
    ∀ {a b R : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 ≤ R),
      barrier a b - freeEnergy a b R
        = a * ((R - critRadius a b)
            * (R - critRadius a b))
          * (R + critRadius a b / 2)
      ∧ freeEnergy a b R ≤ barrier a b
      ∧ (freeEnergy a b R = barrier a b
          ↔ R = critRadius a b)
      ∧ (R ≠ critRadius a b
          → freeEnergy a b R < barrier a b) := barrier_is_maximum_on_nonneg_radius

public theorem radius_sign_regimes_challenge :
    ∀ {a b R : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < R),
      (growth a b R < 0 ↔ R < critRadius a b)
      ∧ (growth a b R = 0 ↔ R = critRadius a b)
      ∧ (0 < growth a b R ↔ critRadius a b < R)
      ∧ (R < critRadius a b → 0 < slope a b R)
      ∧ (critRadius a b < R → slope a b R < 0)
      ∧ (R < zeroRadius a b → 0 < freeEnergy a b R)
      ∧ (zeroRadius a b < R → freeEnergy a b R < 0)
      ∧ (freeEnergy a b R = 0 ↔ R = zeroRadius a b) := radius_sign_regimes

public theorem deviation_evolution_closed_form_challenge :
    ∀ {a b h R x y : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < h) (n : Nat),
    step a b h R - critRadius a b
      = (1 + 3 * a * h) * (R - critRadius a b)
    ∧ iter a b h n R
      = critRadius a b
        + (1 + 3 * a * h) ^ n * (R - critRadius a b)
    ∧ iter a b h n y - iter a b h n x
      = (1 + 3 * a * h) ^ n * (y - x)
    ∧ growth a b (iter a b h n R)
      = (1 + 3 * a * h) ^ n * growth a b R
    ∧ 1 < 1 + 3 * a * h
    ∧ 0 < critRadius a b
    ∧ (critRadius a b < R
        → critRadius a b < iter a b h n R)
    ∧ (R < critRadius a b
        → iter a b h n R < critRadius a b)
    ∧ iter a b h n (critRadius a b) = critRadius a b
    ∧ (R ≠ critRadius a b
        → iter a b h n R ≠ critRadius a b) := deviation_evolution_closed_form

public theorem energy_falls_along_evolution_challenge :
    ∀ {a b h R : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < h) (n : Nat),
    (critRadius a b < R
      → freeEnergy a b (step a b h R)
        < freeEnergy a b R)
    ∧ (0 ≤ R → R < critRadius a b
        → 0 ≤ step a b h R
        → freeEnergy a b (step a b h R)
          < freeEnergy a b R)
    ∧ (critRadius a b < R
        → iter a b h n R < iter a b h (n + 1) R)
    ∧ (R < critRadius a b
        → iter a b h (n + 1) R < iter a b h n R)
    ∧ (critRadius a b < R
        → freeEnergy a b (iter a b h n R)
          < barrier a b) := energy_falls_along_evolution

public theorem supercritical_growth_attainment_challenge :
    ∀ {a b h R T : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < h) (_ : critRadius a b < R),
    (∃ n : Nat, T < iter a b h n R)
    ∧ (∃ n : Nat, T < iter a b h n R - critRadius a b)
    ∧ (∃ n : Nat, T < growth a b (iter a b h n R))
    ∧ (∃ n : Nat, freeEnergy a b (iter a b h n R) < 0)
    ∧ (∀ n : Nat, iter a b h n R ≠ critRadius a b) := supercritical_growth_attainment

public theorem subcritical_collapse_attainment_challenge :
    ∀ {a b h R T : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < h) (_ : R < critRadius a b),
    (∃ n : Nat, iter a b h n R < T)
    ∧ (∃ n : Nat, iter a b h n R ≤ 0)
    ∧ (∀ n : Nat, iter a b h n R ≠ critRadius a b)
    ∧ (∀ n : Nat, iter a b h n R < critRadius a b)
    ∧ 0 < critRadius a b := subcritical_collapse_attainment

public theorem critical_frozen_and_driven_attainment_challenge :
    ∀ {a b h R T : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < h) (_ : 0 < T) (_ : growth a b R ≠ 0),
    (∀ n : Nat,
      iter a b h n (critRadius a b) = critRadius a b)
    ∧ (∀ n : Nat, iter a b 0 n R = R)
    ∧ (∃ h' : Rat, step a b h' R = T
        ∧ ∀ h'' : Rat, step a b h'' R = T → h'' = h')
    ∧ (∃ b' : Rat, critRadius a b' = T
        ∧ ∀ b'' : Rat, critRadius a b'' = T → b'' = b')
    ∧ (∃ a' : Rat, 0 < a' ∧ critRadius a' b = T
        ∧ ∀ a'' : Rat, a'' ≠ 0 → critRadius a'' b = T
          → a'' = a')
    ∧ (∃ R' : Rat, step a b h R' = T
        ∧ ∀ R'' : Rat, step a b h R'' = T → R'' = R') := critical_frozen_and_driven_attainment

public theorem barrier_scaling_laws_challenge :
    ∀ {a b t R : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < t),
    critRadius a (t * b) = t * critRadius a b
    ∧ barrier a (t * b) = (t * t * t) * barrier a b
    ∧ critRadius (t * a) b = critRadius a b / t
    ∧ barrier (t * a) b = barrier a b / (t * t)
    ∧ critRadius (t * a) (t * b) = critRadius a b
    ∧ barrier (t * a) (t * b) = t * barrier a b
    ∧ zeroRadius (t * a) (t * b) = zeroRadius a b
    ∧ freeEnergy a b (t * R)
      = (t * t) * freeEnergy (t * a) b R
    ∧ 0 < barrier a b := barrier_scaling_laws

public theorem no_barrier_regimes_challenge :
    ∀ {a b R : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < R),
    (∀ b' : Rat, b' ≤ 0 → freeEnergy a b' R < 0)
    ∧ (∀ b' : Rat, b' ≤ 0 → 0 < growth a b' R)
    ∧ (∀ a' : Rat, a' ≤ 0 → 0 < freeEnergy a' b R)
    ∧ (∀ a' : Rat, a' ≤ 0 → growth a' b R < 0)
    ∧ freeEnergy 0 b R = b * (R * R)
    ∧ slope 0 b R = 2 * b * R
    ∧ growth 0 b R = -2 * b
    ∧ critRadius a 0 = 0
    ∧ barrier a 0 = 0 := no_barrier_regimes

public theorem laplace_pressure_threshold_challenge :
    ∀ {a b gamma R x y : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < gamma)
    (_ : 0 < R) (_ : 0 < x) (_ : x < y),
    0 < laplace gamma R
    ∧ laplace gamma y < laplace gamma x
    ∧ laplace gamma x / laplace gamma y = y / x
    ∧ laplace gamma (critRadius a b)
      = 3 * a * gamma / b
    ∧ (critRadius a b < R
        ↔ laplace gamma R
          < laplace gamma (critRadius a b))
    ∧ (R < critRadius a b
        ↔ laplace gamma (critRadius a b)
          < laplace gamma R)
    ∧ (laplace gamma x = laplace gamma y ↔ x = y) := laplace_pressure_threshold

public theorem identification_from_critical_and_barrier_challenge :
    ∀ {a b c G : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < c) (_ : 0 < G),
    critRadius (2 * G / (c * c * c)) (3 * G / (c * c))
      = c
    ∧ barrier (2 * G / (c * c * c)) (3 * G / (c * c))
      = G
    ∧ (critRadius a b = c → barrier a b = G
        → a = 2 * G / (c * c * c)
          ∧ b = 3 * G / (c * c))
    ∧ barrier a b
      = b * (critRadius a b * critRadius a b) / 3 := identification_from_critical_and_barrier

public theorem identification_obstructions_challenge :
    (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (critRadius a b) = a)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (critRadius a b) = barrier a b)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (barrier a b) = critRadius a b)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (barrier a b) = a) := identification_obstructions

public theorem falsification_kill_criteria_challenge :
    ∀ {a b h R : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < h) (_ : 0 < R) (n : Nat),
    ¬ barrier a b < freeEnergy a b R
    ∧ (critRadius a b < R → ¬ step a b h R ≤ R)
    ∧ (R < critRadius a b → ¬ R ≤ step a b h R)
    ∧ (R ≠ critRadius a b
        → iter a b h n R ≠ critRadius a b)
    ∧ (R < zeroRadius a b
        → ¬ freeEnergy a b R < 0)
    ∧ (zeroRadius a b < R
        → ¬ 0 < freeEnergy a b R)
    ∧ ¬ barrier a b ≤ 0
    ∧ ¬ zeroRadius a b ≤ critRadius a b
    ∧ (critRadius a b < R
        → ¬ freeEnergy a b (step a b h R)
          ≥ freeEnergy a b R) := falsification_kill_criteria

public theorem capstone_bubble_nucleation_barrier_challenge :
    ∀ {a b h R S T gamma : Rat} (_ : 0 < a) (_ : 0 < b) (_ : 0 < h) (_ : 0 < gamma)
    (_ : critRadius a b < R) (_ : S < critRadius a b) (_ : 0 < S),
    freeEnergy a b R < barrier a b
    ∧ (∃ n : Nat, T < iter a b h n R)
    ∧ (∃ n : Nat,
        freeEnergy a b (iter a b h n R) < 0)
    ∧ (∃ n : Nat, iter a b h n S ≤ 0)
    ∧ barrier a b = 4 * (b * b * b) / (27 * (a * a))
    ∧ (a = 2 * barrier a b / (critRadius a b * critRadius a b * critRadius a b)
      ∧ b = 3 * barrier a b / (critRadius a b * critRadius a b))
    ∧ (¬ ∃ f : Rat → Rat, ∀ a' b' : Rat,
        0 < a' → 0 < b' → f (critRadius a' b') = a')
    ∧ (critRadius a b < S
        ↔ laplace gamma S
          < laplace gamma (critRadius a b))
    ∧ (S < critRadius a b
        ↔ laplace gamma (critRadius a b)
          < laplace gamma S) := capstone_bubble_nucleation_barrier

public theorem admissibleIter_eq_max_challenge :
    ∀ {a b h : Rat}, 0 < a → 0 < b → 0 < h → ∀ (R : Rat) (n : Nat),
      admissibleIter a b h n R = max 0 (iter a b h n R) :=
  admissibleIter_eq_max

public theorem admissible_energy_descent_challenge :
    ∀ {a b h : Rat}, 0 < a → 0 < b → 0 < h → ∀ R : Rat,
      Antitone (fun n => freeEnergy a b (admissibleIter a b h n R)) ∧
        ∀ n : Nat,
          freeEnergy a b (admissibleIter a b h (n + 1) R) <
            freeEnergy a b (admissibleIter a b h n R) ↔
            0 < admissibleIter a b h n R ∧ admissibleIter a b h n R ≠ critRadius a b :=
  admissible_energy_descent

public theorem admissibleIter_zero_iff_challenge :
    ∀ {a b h : Rat}, 0 < a → 0 < b → 0 < h → ∀ (R : Rat) (n : Nat),
      (admissibleIter a b h n R = 0 ↔
        critRadius a b ≤ (1 + 3 * a * h) ^ n * (critRadius a b - R)) :=
  admissibleIter_zero_iff

public theorem admissible_finite_extinction_iff_challenge :
    ∀ {a b h R : Rat}, 0 < a → 0 < b → 0 < h →
      ((∃ n : Nat, ∀ m : Nat, n ≤ m → admissibleIter a b h m R = 0) ↔ R < critRadius a b) :=
  admissible_finite_extinction_iff

public theorem admissible_supercritical_growth_challenge :
    ∀ {a b h R : Rat}, 0 < a → 0 < b → 0 < h → critRadius a b < R →
      (∀ n : Nat, admissibleIter a b h n R = iter a b h n R) ∧
        ∀ target : Rat, ∃ n : Nat, target < admissibleIter a b h n R :=
  admissible_supercritical_growth

public theorem scheduled_radius_formula_challenge :
    ∀ {a b R : Rat} {stepSize : Nat → Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hSteps : ∀ n, 0 < stepSize n) (n : Nat),
    scheduledRadius a b stepSize R n =
      max 0 (critRadius a b + scheduledAmplification a stepSize n * (R - critRadius a b)) :=
  scheduled_radius_formula

public theorem scheduled_extinction_iff_challenge :
    ∀ {a b R : Rat} {stepSize : Nat → Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hSteps : ∀ n, 0 < stepSize n) (n : Nat),
    scheduledRadius a b stepSize R n = 0 ↔
      critRadius a b ≤ scheduledAmplification a stepSize n * (critRadius a b - R) :=
  scheduled_extinction_iff

public theorem scheduled_energy_descent_challenge :
    ∀ {a b R : Rat} {stepSize : Nat → Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hSteps : ∀ n, 0 < stepSize n),
    Antitone (fun n => freeEnergy a b (scheduledRadius a b stepSize R n)) ∧
      ∀ n : Nat,
        freeEnergy a b (scheduledRadius a b stepSize R (n + 1)) <
          freeEnergy a b (scheduledRadius a b stepSize R n) ↔
          0 < scheduledRadius a b stepSize R n ∧
            scheduledRadius a b stepSize R n ≠ critRadius a b :=
  scheduled_energy_descent
