/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.VerificationProtocol.Basic
public import LeanPool.VerificationProtocol.ErrorPropagation
public import LeanPool.VerificationProtocol.Gates
public import LeanPool.VerificationProtocol.Identifiability
public import LeanPool.VerificationProtocol.MultipleTesting

namespace LeanPool.VerificationProtocol

challenge_pair

theorem critical_threshold_challenge :
    ∀ (pred obs sigma : Rat), 0 < sigma →
    Passes pred obs sigma (zScore pred obs sigma)
      ∧ (∀ k : Rat, Passes pred obs sigma k
          ↔ zScore pred obs sigma ≤ k)
      ∧ (∀ k : Rat, k < zScore pred obs sigma
          → Fails pred obs sigma k) :=
  critical_threshold

theorem threshold_tradeoff_challenge :
    ∀ (t₁ t₂ : Rat), t₁ ≤ t₂ → ∀ (l : List Rat),
    countAbove t₂ l ≤ countAbove t₁ l
      ∧ countAtOrBelow t₁ l ≤ countAtOrBelow t₂ l
      ∧ countAbove t₁ l + countAtOrBelow t₁ l = l.length
      ∧ countAbove t₂ l + countAtOrBelow t₂ l = l.length :=
  threshold_tradeoff

theorem any_target_reachable_by_fitting_challenge :
    ∀ (target a b : Rat), a ≠ 0 → b ≠ 0 →
    productObs a (target / a) = target
      ∧ productObs (target / b) b = target :=
  any_target_reachable_by_fitting

theorem product_level_set_is_rescaling_orbit_challenge :
    ∀ (a₁ b₁ a₂ b₂ : Rat),
    productObs a₁ b₁ = productObs a₂ b₂ → a₁ ≠ 0 → a₂ ≠ 0 →
    ∃ c : Rat, c ≠ 0 ∧ a₂ = c * a₁ ∧ b₂ = b₁ / c :=
  product_level_set_is_rescaling_orbit

theorem two_observations_identify_affine_challenge :
    ∀ (x₁ x₂ : Rat),
    (∀ a b : Rat, x₁ ≠ x₂ →
      slopeOf x₁ (affineObs a b x₁) x₂ (affineObs a b x₂) = a
        ∧ interceptOf x₁ (affineObs a b x₁) x₂
            (affineObs a b x₂) = b)
      ∧ (x₁ = x₂ → ∃ a₁ b₁ a₂ b₂ : Rat, a₁ ≠ a₂
          ∧ affineObs a₁ b₁ x₁ = affineObs a₂ b₂ x₁
          ∧ affineObs a₁ b₁ x₂ = affineObs a₂ b₂ x₂) :=
  two_observations_identify_affine

theorem affine_interval_image_exact_pos_challenge :
    ∀ (a b lo hi t : Rat), 0 < a →
    ((∃ x : Rat, InInterval lo hi x ∧ a * x + b = t)
      ↔ InInterval (a * lo + b) (a * hi + b) t) :=
  affine_interval_image_exact_pos

theorem product_error_propagation_challenge :
    ∀ (a b da db : Rat),
    (a + da) * (b + db) - a * b
        = a * db + b * da + da * db
      ∧ absRat ((a + da) * (b + db) - a * b)
          ≤ absRat a * absRat db + absRat b * absRat da
            + absRat da * absRat db
      ∧ (∃ a' b' da' db' : Rat,
          absRat b' * absRat da' + absRat a' * absRat db'
            < absRat ((a' + da') * (b' + db') - a' * b')) :=
  product_error_propagation

theorem agreement_not_correctness_challenge :
    ∀ D : Rat, ∃ truth r₁ r₂ : Rat,
      r₁ = r₂ ∧ absRat (r₁ - truth) = absRat D
        ∧ absRat (r₂ - truth) = absRat D :=
  agreement_not_correctness

theorem chebyshev_counting_bound_challenge :
    ∀ (c t : Rat), 0 ≤ t → ∀ (l : List Rat),
    (countFar c t l : Rat) * (t * t) ≤ sumSqDev c l :=
  chebyshev_counting_bound

theorem union_bound_challenge :
    ∀ (l : List Rat),
    (∀ p ∈ l, 0 ≤ p ∧ p ≤ 1) →
    1 - prodOneMinus l ≤ sumR l
      ∧ 1 - sumR l ≤ prodOneMinus l :=
  union_bound

theorem look_elsewhere_inflation_challenge :
    ∀ (m : Nat) (α : Rat), 0 ≤ α → α ≤ 1 →
    (∀ l : List Rat, l.length = m
      → (∀ p ∈ l, 0 ≤ p ∧ p ≤ α)
      → 1 - prodOneMinus l ≤ (m : Rat) * α)
      ∧ sumR (List.replicate m α) = (m : Rat) * α
      ∧ sumR (List.replicate 20 (1 / 20 : Rat)) = 1
      ∧ (1 : Rat) / 20 < 1 :=
  look_elsewhere_inflation

theorem alpha_spending_sound_challenge :
    ∀ (spent remaining : List Rat) (α : Rat),
    sumR (spent ++ remaining) ≤ α →
    (∀ p ∈ spent ++ remaining, 0 ≤ p) →
    sumR spent + sumR remaining ≤ α
      ∧ sumR spent ≤ α
      ∧ ∀ p ∈ spent, p ≤ α :=
  alpha_spending_sound

theorem bayes_threshold_crossing_challenge :
    ∀ (priorOdds lr T : Rat), 0 < priorOdds →
    (T ≤ posteriorOdds priorOdds lr
      ↔ T / priorOdds ≤ lr) :=
  bayes_threshold_crossing

theorem gate_composition_soundness_challenge :
    ∀ (l₁ l₂ : List GateStatus),
    (allPass (l₁ ++ l₂) ↔ allPass l₁ ∧ allPass l₂)
      ∧ (∀ (l : List GateStatus) (s : GateStatus),
          s ∈ l → s ≠ GateStatus.pass → ¬ allPass l)
      ∧ countStatus GateStatus.pass (l₁ ++ l₂)
          + countStatus GateStatus.openGate (l₁ ++ l₂)
          + countStatus GateStatus.fit (l₁ ++ l₂)
          + countStatus GateStatus.fail (l₁ ++ l₂)
          = (l₁ ++ l₂).length :=
  gate_composition_soundness

theorem declared_ledger_audit_challenge :
    countStatus GateStatus.pass declaredStatuses = 6
      ∧ countStatus GateStatus.openGate declaredStatuses = 7
      ∧ countStatus GateStatus.fit declaredStatuses = 1
      ∧ countStatus GateStatus.fail declaredStatuses = 4
      ∧ ¬ allPass declaredStatuses
      ∧ (378 : Rat) / 100 < 508 / 100
      ∧ discrepancy 95 92 / 95 = 3 / 95
      ∧ discrepancy 520693 520685 / 520693 = 8 / 520693
      ∧ 1 + 6 + 12 = 19 :=
  declared_ledger_audit

end LeanPool.VerificationProtocol
