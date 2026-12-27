/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.BubbleNucleationBarrier.Attainment
public import LeanPool.BubbleNucleationBarrier.Basic
public import LeanPool.BubbleNucleationBarrier.Evolution
public import LeanPool.BubbleNucleationBarrier.Falsification
public import LeanPool.BubbleNucleationBarrier.Regimes

open LeanPool.BubbleNucleationBarrier

challenge_pair


theorem known_nucleation_relations_challenge :
    ∀ {a b R : Rat} (ha : 0 < a) (hb : 0 < b),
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

theorem barrier_is_maximum_on_nonneg_radius_challenge :
    ∀ {a b R : Rat} (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R),
      barrier a b - freeEnergy a b R
        = a * ((R - critRadius a b)
            * (R - critRadius a b))
          * (R + critRadius a b / 2)
      ∧ freeEnergy a b R ≤ barrier a b
      ∧ (freeEnergy a b R = barrier a b
          ↔ R = critRadius a b)
      ∧ (R ≠ critRadius a b
          → freeEnergy a b R < barrier a b) := barrier_is_maximum_on_nonneg_radius

theorem radius_sign_regimes_challenge :
    ∀ {a b R : Rat} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R),
      (growth a b R < 0 ↔ R < critRadius a b)
      ∧ (growth a b R = 0 ↔ R = critRadius a b)
      ∧ (0 < growth a b R ↔ critRadius a b < R)
      ∧ (R < critRadius a b → 0 < slope a b R)
      ∧ (critRadius a b < R → slope a b R < 0)
      ∧ (R < zeroRadius a b → 0 < freeEnergy a b R)
      ∧ (zeroRadius a b < R → freeEnergy a b R < 0)
      ∧ (freeEnergy a b R = 0 ↔ R = zeroRadius a b) := radius_sign_regimes

theorem deviation_evolution_closed_form_challenge :
    ∀ {a b h R x y : Rat} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (n : Nat),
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

theorem energy_falls_along_evolution_challenge :
    ∀ {a b h R : Rat} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (n : Nat),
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

theorem supercritical_growth_attainment_challenge :
    ∀ {a b h R T : Rat} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : critRadius a b < R),
    (∃ n : Nat, T < iter a b h n R)
    ∧ (∃ n : Nat, T < iter a b h n R - critRadius a b)
    ∧ (∃ n : Nat, T < growth a b (iter a b h n R))
    ∧ (∃ n : Nat, freeEnergy a b (iter a b h n R) < 0)
    ∧ (∀ n : Nat, iter a b h n R ≠ critRadius a b) := supercritical_growth_attainment

theorem subcritical_collapse_attainment_challenge :
    ∀ {a b h R T : Rat} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : R < critRadius a b),
    (∃ n : Nat, iter a b h n R < T)
    ∧ (∃ n : Nat, iter a b h n R ≤ 0)
    ∧ (∀ n : Nat, iter a b h n R ≠ critRadius a b)
    ∧ (∀ n : Nat, iter a b h n R < critRadius a b)
    ∧ 0 < critRadius a b := subcritical_collapse_attainment

theorem critical_frozen_and_driven_attainment_challenge :
    ∀ {a b h R T : Rat} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hT : 0 < T) (hg : growth a b R ≠ 0),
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

theorem barrier_scaling_laws_challenge :
    ∀ {a b t R : Rat} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t),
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

theorem no_barrier_regimes_challenge :
    ∀ {a b R : Rat} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R),
    (∀ b' : Rat, b' ≤ 0 → freeEnergy a b' R < 0)
    ∧ (∀ b' : Rat, b' ≤ 0 → 0 < growth a b' R)
    ∧ (∀ a' : Rat, a' ≤ 0 → 0 < freeEnergy a' b R)
    ∧ (∀ a' : Rat, a' ≤ 0 → growth a' b R < 0)
    ∧ freeEnergy 0 b R = b * (R * R)
    ∧ slope 0 b R = 2 * b * R
    ∧ growth 0 b R = -2 * b
    ∧ critRadius a 0 = 0
    ∧ barrier a 0 = 0 := no_barrier_regimes

theorem laplace_pressure_threshold_challenge :
    ∀ {a b gamma R x y : Rat} (ha : 0 < a) (hb : 0 < b) (hg : 0 < gamma) (hR : 0 < R) (hx : 0 < x) (hxy : x < y),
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

theorem identification_from_critical_and_barrier_challenge :
    ∀ {a b c G : Rat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hG : 0 < G),
    critRadius (2 * G / (c * c * c)) (3 * G / (c * c))
      = c
    ∧ barrier (2 * G / (c * c * c)) (3 * G / (c * c))
      = G
    ∧ (critRadius a b = c → barrier a b = G
        → a = 2 * G / (c * c * c)
          ∧ b = 3 * G / (c * c))
    ∧ barrier a b
      = b * (critRadius a b * critRadius a b) / 3 := identification_from_critical_and_barrier

theorem identification_obstructions_challenge :
    (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (critRadius a b) = a)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (critRadius a b) = barrier a b)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (barrier a b) = critRadius a b)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (barrier a b) = a) := identification_obstructions

theorem falsification_kill_criteria_challenge :
    ∀ {a b h R : Rat} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hR : 0 < R) (n : Nat),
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

theorem capstone_bubble_nucleation_barrier_challenge :
    ∀ {a b h R S T gamma : Rat} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hg : 0 < gamma) (hR : critRadius a b < R) (hS : S < critRadius a b) (hSpos : 0 < S),
    freeEnergy a b R < barrier a b
    ∧ (∃ n : Nat, T < iter a b h n R)
    ∧ (∃ n : Nat,
        freeEnergy a b (iter a b h n R) < 0)
    ∧ (∃ n : Nat, iter a b h n S ≤ 0)
    ∧ barrier a b = 4 * (b * b * b) / (27 * (a * a))
    ∧ (critRadius a b = critRadius a b
        → barrier a b = barrier a b
        → a = 2 * barrier a b
            / (critRadius a b * critRadius a b
              * critRadius a b)
          ∧ b = 3 * barrier a b
            / (critRadius a b * critRadius a b))
    ∧ (¬ ∃ f : Rat → Rat, ∀ a' b' : Rat,
        0 < a' → 0 < b' → f (critRadius a' b') = a')
    ∧ (critRadius a b < S
        ↔ laplace gamma S
          < laplace gamma (critRadius a b))
    ∧ (S < critRadius a b
        ↔ laplace gamma (critRadius a b)
          < laplace gamma S) := capstone_bubble_nucleation_barrier
