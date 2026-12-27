/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.LightBounceMassFeedback.Attainment
public import LeanPool.LightBounceMassFeedback.Basic
public import LeanPool.LightBounceMassFeedback.Evolution
public import LeanPool.LightBounceMassFeedback.Falsification
public import LeanPool.LightBounceMassFeedback.Regimes

/-! # Light bounce and mass feedback exercises -/

open LeanPool.LightBounceMassFeedback

challenge_pair

public theorem channel_maps_and_inversion_challenge :
    ∀ {u x m l : Rat} (_ : 0 < u) (_ : 0 ≤ x)
      (_ : 0 ≤ m) (_ : m < 1)
      (_ : 0 ≤ l) (_ : l < 1),
    0 ≤ mu x ∧ mu x < 1
      ∧ 0 ≤ ell u x ∧ ell u x < 1
      ∧ widthOfMu (mu x) = x
      ∧ mu (widthOfMu m) = m
      ∧ widthOfEll u (ell u x) = x
      ∧ ell u (widthOfEll u l) = l
      ∧ ell u x = mu (u * x)
      ∧ (mu x = 0 ↔ x = 0)
      ∧ (ell u x = 0 ↔ x = 0) := channel_maps_and_inversion

public theorem mass_channel_readout_challenge :
    ∀ {x M : Rat} (_ : 0 ≤ x) (_ : 0 < M),
    reportedMass x M = (1 - mu x) * M
      ∧ massDeficit x M = mu x * M
      ∧ massDeficit x M / reportedMass x M = x
      ∧ (reportedMass x M < M ↔ 0 < x)
      ∧ (massDeficit x M = 0 ↔ x = 0)
      ∧ widthOfMu (massDeficit x M / M) = x := mass_channel_readout

public theorem light_bounce_channel_readout_challenge :
    ∀ {z u x : Rat} (_ : 1 < z) (_ : 0 < u)
      (_ : 0 ≤ x),
    bounceAmp z u x
        = LeanPool.BounceInterface.rSharp z
          * (1 - ell u x)
      ∧ (LeanPool.BounceInterface.rSharp z
          / bounceAmp z u x - 1) / u = x
      ∧ 0 < bounceAmp z u x
      ∧ (bounceAmp z u x
          < LeanPool.BounceInterface.rSharp z
        ↔ 0 < x)
      ∧ widthOfEll u
          (1 - bounceAmp z u x
            / LeanPool.BounceInterface.rSharp z)
        = x := light_bounce_channel_readout

public theorem coupled_step_mutual_effect_challenge :
    ∀ {a b p q : Rat} (_ : 0 < a) (_ : 0 < b)
      (_ : p ≠ q),
    stepP b p q ≠ p
    ∧ stepQ a p q ≠ q
    ∧ stepP b p q - p = b * (q - p)
    ∧ stepQ a p q - q = a * (p - q)
    ∧ (p < q → p < stepP b p q ∧ stepQ a p q < q)
    ∧ (q < p → stepP b p q < p ∧ q < stepQ a p q)
    ∧ (stepP b p q = p ↔ b = 0 ∨ p = q)
    ∧ (stepQ a p q = q ↔ a = 0 ∨ p = q) := coupled_step_mutual_effect

public theorem invariant_and_difference_evolution_challenge :
    ∀ {a b p q : Rat} (_ : a + b ≠ 0) (t : Nat),
    a * (evolve a b p q t).1
        + b * (evolve a b p q t).2
      = a * p + b * q
    ∧ (evolve a b p q t).1 - (evolve a b p q t).2
      = powR (factor a b) t * (p - q)
    ∧ consensus a b (evolve a b p q t).1
          (evolve a b p q t).2
        = consensus a b p q
    ∧ a * (p - consensus a b p q)
        + b * (q - consensus a b p q) = 0 := invariant_and_difference_evolution

public theorem closed_form_evolution_challenge :
    ∀ {a b p q : Rat} (_ : a + b ≠ 0) (t : Nat),
    (evolve a b p q t).1
      = consensus a b p q
        + b / (a + b)
          * (powR (factor a b) t * (p - q))
    ∧ (evolve a b p q t).2
      = consensus a b p q
        - a / (a + b)
          * (powR (factor a b) t * (p - q))
    ∧ (evolve a b p q t).1 - consensus a b p q
      = b / (a + b)
        * (powR (factor a b) t * (p - q))
    ∧ (evolve a b p q t).2 - consensus a b p q
      = - (a / (a + b)
        * (powR (factor a b) t * (p - q))) := closed_form_evolution

public theorem variance_dissipation_challenge :
    ∀ {a b p q : Rat} (_ : 0 < a) (_ : 0 < b)
      (t : Nat),
    varOf a b (consensus a b p q)
          (evolve a b p q t).1 (evolve a b p q t).2
      = powR (factor a b * factor a b) t
        * varOf a b (consensus a b p q) p q
    ∧ 0 ≤ varOf a b (consensus a b p q) p q
    ∧ (varOf a b (consensus a b p q) p q = 0
        ↔ p = q)
    ∧ (0 < a + b ∧ a + b < 2
        → factor a b * factor a b < 1) := variance_dissipation

public theorem consensus_attainment_challenge :
    ∀ {a b p q : Rat} (_ : 0 < a) (_ : 0 < b)
      (_ : a + b < 2),
    (∀ eps : Rat, 0 < eps → ∃ t : Nat,
      absR ((evolve a b p q t).1
        - consensus a b p q) < eps
      ∧ absR ((evolve a b p q t).2
        - consensus a b p q) < eps)
    ∧ (∀ t : Nat,
      ((evolve a b p q t).1 = consensus a b p q
        ∧ (evolve a b p q t).2 = consensus a b p q)
      ↔ (p = q ∨ (factor a b = 0 ∧ 0 < t)))
    ∧ absR (factor a b) < 1
    ∧ (p ≤ consensus a b p q ∨ q ≤ consensus a b p q) := consensus_attainment

public theorem driven_attainment_challenge :
    ∀ {a b p q target : Rat} (_ : a + b ≠ 0),
    (∀ d : Rat,
      consensus a b (stepPd d b p q)
          (stepQd d a p q)
        = consensus a b p q + d
      ∧ stepPd d b p q - stepQd d a p q
        = factor a b * (p - q))
    ∧ (∃ d : Rat,
        consensus a b (stepPd d b p q)
            (stepQd d a p q) = target
        ∧ ∀ d' : Rat,
            consensus a b (stepPd d' b p q)
                (stepQd d' a p q) = target
            → d' = d)
    ∧ stepPd (target - p) b p p = target
    ∧ stepQd (target - p) a p p = target := driven_attainment

public theorem critical_and_unstable_regimes_challenge :
    ∀ {a b p q : Rat} (_ : 0 < a) (_ : 0 < b),
    (a + b = 1
      → evolve a b p q 1
        = (consensus a b p q, consensus a b p q))
    ∧ (1 < a + b → p < q
        → (evolve a b p q 1).2
          < (evolve a b p q 1).1)
    ∧ (a + b < 1 → p < q
        → (evolve a b p q 1).1
          < (evolve a b p q 1).2)
    ∧ (a + b = 2 → ∀ t : Nat,
        absR ((evolve a b p q t).1
            - (evolve a b p q t).2)
          = absR (p - q))
    ∧ (2 < a + b → p ≠ q
        → absR (p - q)
          < absR ((evolve a b p q 1).1
              - (evolve a b p q 1).2)
          ∧ varOf a b (consensus a b p q) p q
            < varOf a b (consensus a b p q)
                (evolve a b p q 1).1
                (evolve a b p q 1).2) := critical_and_unstable_regimes

public theorem feedback_off_and_one_way_challenge :
    ∀ {a b p q : Rat},
    (∀ t : Nat, (evolve 0 b p q t).2 = q
      ∧ (evolve 0 b p q t).1
        = q + powR (1 - b) t * (p - q))
    ∧ (∀ t : Nat, (evolve a 0 p q t).1 = p
      ∧ (evolve a 0 p q t).2
        = p + powR (1 - a) t * (q - p))
    ∧ (∀ t : Nat, evolve 0 0 p q t = (p, q))
    ∧ (stepP b p q = p ↔ b = 0 ∨ p = q)
    ∧ (stepQ a p q = q ↔ a = 0 ∨ p = q)
    ∧ (0 < b → b < 2 → ∀ eps : Rat, 0 < eps →
        ∃ n : Nat, ∀ t : Nat, n ≤ t → absR ((evolve 0 b p q t).1 - q) < eps)
    ∧ (0 < a → a < 2 → ∀ eps : Rat, 0 < eps →
        ∃ n : Nat, ∀ t : Nat, n ≤ t → absR ((evolve a 0 p q t).2 - p) < eps) :=
  feedback_off_and_one_way

public theorem cross_channel_prediction_challenge :
    ∀ {a b p q z u M H : Rat} (_ : 0 < a) (_ : 0 < b)
      (_ : 1 < z) (_ : 0 < u) (_ : 0 < M)
      (_ : 0 ≤ consensus a b p q),
    massDeficit (consensus a b p q) M
      = mu (consensus a b p q) * M
    ∧ bounceAmp z u (consensus a b p q)
      = LeanPool.BounceInterface.rSharp z
        * (1 - ell u (consensus a b p q))
    ∧ widthOfMu
        (massDeficit (consensus a b p q) M / M)
      = consensus a b p q
    ∧ widthOfEll u
        (1 - bounceAmp z u (consensus a b p q)
          / LeanPool.BounceInterface.rSharp z)
      = consensus a b p q
    ∧ sigmaOf H (consensus a b p q)
      = consensus a b p q * H
    ∧ (∀ t : Nat,
        (evolve a b p q t).1 - (evolve a b p q t).2
          = powR (factor a b) t * (p - q))
    ∧ (a ≤ 1 → b ≤ 1 → 0 ≤ p → 0 ≤ q → p ≠ q →
        recoverFeedback z u M
          (readChannels z u M (evolve a b p q 0))
          (readChannels z u M (evolve a b p q 1)) = ((a, b), (p, q)))
    ∧ (a ≤ 1 → b ≤ 1 → ∀ lo hi, lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi →
        ∀ t, (lo ≤ (evolve a b p q t).1 ∧ (evolve a b p q t).1 ≤ hi) ∧
          (lo ≤ (evolve a b p q t).2 ∧ (evolve a b p q t).2 ≤ hi)) := cross_channel_prediction

public theorem one_channel_obstruction_challenge :
    ∀ {a b p q : Rat} (_ : 0 < a) (_ : 0 < b),
    (∃ q1 q2 : Rat, 0 ≤ q1 ∧ 0 ≤ q2 ∧ q1 ≠ q2
      ∧ consensus a b p q1 ≠ consensus a b p q2)
    ∧ (∀ a2 b2 : Rat, a2 + b2 ≠ 0
        → b / (a + b) ≠ b2 / (a2 + b2)
        → p ≠ q
        → consensus a b p q
          ≠ consensus a2 b2 p q)
    ∧ consensus a b p q
      = p + b / (a + b) * (q - p)
    ∧ (∀ M : Rat, 0 < M → 0 ≤ p → 0 ≤ stepP b p q →
        massDeficit p M / reportedMass p M +
          ((massDeficit (stepP b p q) M / reportedMass (stepP b p q) M) -
            (massDeficit p M / reportedMass p M)) / b = q) := one_channel_obstruction

public theorem mass_record_iff_challenge :
    ∀ {a b p q a' b' p' q' M : Rat},
      (_ : 0 ≤ a ∧ a ≤ 1) → (_ : 0 ≤ b ∧ b ≤ 1) →
      (_ : 0 ≤ a' ∧ a' ≤ 1) → (_ : 0 ≤ b' ∧ b' ≤ 1) →
      (_ : 0 ≤ p) → (_ : 0 ≤ q) → (_ : 0 ≤ p') → (_ : 0 ≤ q') →
      (_ : 0 < M) → (_ : b * (q - p) ≠ 0) →
      ((∀ t : Nat, t < 3 →
          reportedMass (evolve a b p q t).1 M = reportedMass (evolve a' b' p' q' t).1 M) ↔
        p = p' ∧ b * (q - p) = b' * (q' - p') ∧ a + b = a' + b') ∧
      ((∀ t : Nat,
          reportedMass (evolve a b p q t).1 M = reportedMass (evolve a' b' p' q' t).1 M) ↔
        p = p' ∧ b * (q - p) = b' * (q' - p') ∧ a + b = a' + b') := mass_record_iff

public theorem falsification_kill_criteria_challenge :
    ∀ {a b p q : Rat} (_ : 0 < a) (_ : 0 < b)
      (_ : a + b < 2) (_ : p ≠ q),
    (∀ t : Nat, 0 < t
      → absR ((evolve a b p q t).1
            - (evolve a b p q t).2)
          < absR (p - q))
    ∧ (a + b ≤ 1 → p < q
        → ¬ (evolve a b p q 1).2
            < (evolve a b p q 1).1)
    ∧ (∀ t : Nat,
        ¬ a * (evolve a b p q t).1
            + b * (evolve a b p q t).2
          ≠ a * p + b * q)
    ∧ varOf a b (consensus a b p q)
          (evolve a b p q 1).1 (evolve a b p q 1).2
        < varOf a b (consensus a b p q) p q
    ∧ (∀ t : Nat, factor a b ≠ 0
        → ¬ ((evolve a b p q t).1
              = consensus a b p q
            ∧ (evolve a b p q t).2
              = consensus a b p q)) := falsification_kill_criteria

public theorem capstone_light_bounce_mass_feedback_challenge :
    ∀ {a b p q z u M H : Rat} (_ : 0 < a) (_ : 0 < b)
      (_ : a + b < 2) (_ : p ≠ q)
      (_ : 0 ≤ u) (_ : 0 < H) (_ : 0 < consensus a b p q),
    (stepP b p q ≠ p ∧ stepQ a p q ≠ q)
    ∧ (∀ t : Nat,
        a * (evolve a b p q t).1
            + b * (evolve a b p q t).2
          = a * p + b * q
        ∧ (evolve a b p q t).1
            - (evolve a b p q t).2
          = powR (factor a b) t * (p - q))
    ∧ (∀ eps : Rat, 0 < eps → ∃ t : Nat,
        absR ((evolve a b p q t).1
            - consensus a b p q) < eps
        ∧ absR ((evolve a b p q t).2
            - consensus a b p q) < eps)
    ∧ massDeficit (consensus a b p q) M
      = mu (consensus a b p q) * M
    ∧ bounceAmp z u (consensus a b p q)
      = LeanPool.BounceInterface.rSharp z
        * (1 - ell u (consensus a b p q))
    ∧ 0 < sigmaOf H (consensus a b p q) := capstone_light_bounce_mass_feedback

