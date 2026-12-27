/-
Copyright (c) 2026 SigmaGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SigmaGeometry.ShellAction
meta import LeanPoolLinters.Challenge

public import LeanPool.SigmaGeometry.Basic
public import LeanPool.SigmaGeometry.Carbon
public import LeanPool.SigmaGeometry.Geometry
public import LeanPool.SigmaGeometry.Healing
public import LeanPool.SigmaGeometry.Normalization
public import LeanPool.SigmaGeometry.Obstruction

/-! # Sigma geometry exercises -/

open LeanPool.SigmaGeometry

challenge_pair

public theorem shell_action_normalization_challenge :
    ∀ {x y z : Rat}, x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 →
      shellQuadratic faceDirs x y z / shellQuadratic shellDirs x y z = 1 / 3 ∧
      shellQuadratic shellDirs x y z / (361 * (x ^ 2 + y ^ 2 + z ^ 2)) = tangentRatio :=
  _root_.LeanPool.SigmaGeometry.shell_action_normalization

public theorem gap_factor_challenge :
    xiSqCandidate / tangentRatio = 19 / 2 := gap_factor

public theorem weighted_eq_count_iff_mean_challenge :
    ∀ {w a W n : Rat}, 0 < a → 0 < W → 0 < n →
      (weightedShare w a W = countShare a n ↔ w = W / n) := weighted_eq_count_iff_mean

public theorem twoClass_eq_count_iff_challenge :
    ∀ {wf we a b : Rat}, 0 < a → 0 < b → 0 < wf → 0 < we →
      (twoClassShare wf we a b = countShare a (a + b) ↔ wf = we) := twoClass_eq_count_iff

public theorem interpShare_eq_candidate_iff_challenge :
    ∀ {s : Rat}, 0 ≤ s → (interpShare s = 6 / 19 ↔ s = 0) := interpShare_eq_candidate_iff

public theorem sector_ratio_le_tangent_challenge :
    ∀ (rho p : Rat), 0 < rho → 0 ≤ p →
      sectorRatio rho p ≤ tangentRatio := sector_ratio_le_tangent

public theorem sector_ratio_lt_candidate_challenge :
    ∀ (rho p : Rat), 0 < rho → 0 ≤ p →
      sectorRatio rho p < xiSqCandidate := sector_ratio_lt_candidate

public theorem compensated_eq_candidate_impossible_challenge :
    ∀ {rho S0 : Rat}, 0 < rho → rho ≤ S0 →
      (12 * rho / 361) / S0 ≠ 6 / 19 := compensated_eq_candidate_impossible

public theorem stiffness_forced_iff_challenge :
    ∀ (k : Rat), k / 361 = 6 / 19 ↔ k = 114 := stiffness_forced_iff

public theorem mass_sq_forced_iff_challenge :
    ∀ (m : Rat), m ≠ 0 → (12 / m = 6 / 19 ↔ m = 38) := mass_sq_forced_iff

public theorem softened_ratio_forced_iff_challenge :
    ∀ {w : Rat}, w < 361 → (12 / (361 - w) = 6 / 19 ↔ w = 323) := softened_ratio_forced_iff

public theorem xi_real_enclosures_challenge :
    (5619 / 10000 < xiCandidateReal
      ∧ xiCandidateReal < 5620 / 10000)
    ∧ (1823 / 10000 < xiTangentReal
      ∧ xiTangentReal < 1824 / 10000) := xi_real_enclosures

public theorem sigma_conditional_sector_below_candidate_challenge :
    ∀ {xiT xiC : ℝ}, xiT = xiTangentReal → xiC = xiCandidateReal →
      sigmaScaledReal xiT < sigmaScaledReal xiC
      ∧ 855 * (1823 / 10000) < sigmaScaledReal xiT
      ∧ sigmaScaledReal xiT < 855 * (1824 / 10000)
      ∧ 855 * (5619 / 10000) < sigmaScaledReal xiC
      ∧ sigmaScaledReal xiC < 855 * (5620 / 10000) := sigma_conditional_sector_below_candidate

public theorem rSharp_signed_eq_3pct_iff_challenge :
    ∀ {z : Rat}, rSharp z = 3 / 100 ↔ z = 103 / 97 := rSharp_signed_eq_3pct_iff

public theorem carbon_spacing_cbrt_bounds_challenge :
    128 / 100 < (20975 / 10000 : ℝ) ^ ((1 : ℝ) / 3)
      ∧ (20975 / 10000 : ℝ) ^ ((1 : ℝ) / 3) < 129 / 100 := carbon_spacing_cbrt_bounds

public theorem two_front_unique_challenge :
    ∀ {a b a' b' W1 W2 y1 y2 : Rat}, W1 ≠ W2 →
      a * W1 + b = y1 → a * W2 + b = y2 →
      a' * W1 + b' = y1 → a' * W2 + b' = y2 →
      a = a' ∧ b = b' := two_front_unique

