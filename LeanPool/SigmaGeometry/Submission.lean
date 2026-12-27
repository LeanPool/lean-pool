/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.SigmaGeometry.Basic
public import LeanPool.SigmaGeometry.Carbon
public import LeanPool.SigmaGeometry.Geometry
public import LeanPool.SigmaGeometry.Healing
public import LeanPool.SigmaGeometry.Normalization
public import LeanPool.SigmaGeometry.Obstruction
meta import LeanPoolLinters.Challenge

/-!
# SigmaGeometry exercises

Statements for the registered project results.
-/

open LeanPool.SigmaGeometry

challenge_pair

public theorem gap_factor_challenge : xiSqCandidate / tangentRatio = 19 / 2 :=
  _root_.LeanPool.SigmaGeometry.gap_factor

public theorem face_count_fraction_eq_candidate_challenge :
    (faceDirs.length : Rat) / siteDirs.length = xiSqCandidate :=
  _root_.LeanPool.SigmaGeometry.face_count_fraction_eq_candidate

public theorem weighted_face_share_challenge :
    sumOver shellWeight faceDirs / sumOver shellWeight siteDirs = 1 / 2 :=
  _root_.LeanPool.SigmaGeometry.weighted_face_share

public theorem weighted_eq_count_iff_mean_challenge :
    ∀ {w a W n : Rat}, 0 < a → 0 < W → 0 < n →
      (weightedShare w a W = countShare a n ↔ w = W / n) :=
  _root_.LeanPool.SigmaGeometry.weighted_eq_count_iff_mean

public theorem twoClass_eq_count_iff_challenge :
    ∀ {wf we a b : Rat}, 0 < a → 0 < b → 0 < wf → 0 < we →
      (twoClassShare wf we a b = countShare a (a + b) ↔ wf = we) :=
  _root_.LeanPool.SigmaGeometry.twoClass_eq_count_iff

public theorem interpShare_eq_candidate_iff_challenge :
    ∀ {s : Rat}, 0 ≤ s → (interpShare s = 6 / 19 ↔ s = 0) :=
  _root_.LeanPool.SigmaGeometry.interpShare_eq_candidate_iff

public theorem sector_ratio_le_tangent_challenge :
    ∀ rho p : Rat, 0 < rho → 0 ≤ p → sectorRatio rho p ≤ tangentRatio :=
  _root_.LeanPool.SigmaGeometry.sector_ratio_le_tangent

public theorem sector_ratio_lt_candidate_challenge :
    ∀ rho p : Rat, 0 < rho → 0 ≤ p → sectorRatio rho p < xiSqCandidate :=
  _root_.LeanPool.SigmaGeometry.sector_ratio_lt_candidate

public theorem compensated_eq_candidate_impossible_challenge :
    ∀ {rho S0 : Rat}, 0 < rho → rho ≤ S0 → (12 * rho / 361) / S0 ≠ 6 / 19 :=
  _root_.LeanPool.SigmaGeometry.compensated_eq_candidate_impossible

public theorem stiffness_forced_iff_challenge :
    ∀ k : Rat, k / 361 = 6 / 19 ↔ k = 114 :=
  _root_.LeanPool.SigmaGeometry.stiffness_forced_iff

public theorem mass_sq_forced_iff_challenge :
    ∀ m : Rat, m ≠ 0 → (12 / m = 6 / 19 ↔ m = 38) :=
  _root_.LeanPool.SigmaGeometry.mass_sq_forced_iff

public theorem softened_ratio_forced_iff_challenge :
    ∀ {w : Rat}, w < 361 → (12 / (361 - w) = 6 / 19 ↔ w = 323) :=
  _root_.LeanPool.SigmaGeometry.softened_ratio_forced_iff

public theorem candidate_healing_length_bounds_challenge :
    5619 / 10000 < candidateHealingLength ∧ candidateHealingLength < 5620 / 10000 :=
  _root_.LeanPool.SigmaGeometry.candidate_healing_length_bounds

public theorem sigma_sector_below_candidate_challenge :
    sigmaReadout tangentHealingLength < sigmaReadout candidateHealingLength :=
  _root_.LeanPool.SigmaGeometry.sigma_sector_below_candidate

public theorem rSharp_eq_3pct_iff_challenge :
    ∀ {z : Rat}, 0 < z → (rSharp z = 3 / 100 ↔ z = 103 / 97) :=
  _root_.LeanPool.SigmaGeometry.rSharp_eq_3pct_iff

public theorem carbon_spacing_bounds_challenge :
    128 / 100 < carbonSpacing ∧ carbonSpacing < 129 / 100 :=
  _root_.LeanPool.SigmaGeometry.carbon_spacing_bounds

public theorem two_front_unique_challenge :
    ∀ {a b a' b' W1 W2 y1 y2 : Rat}, W1 ≠ W2 →
      a * W1 + b = y1 → a * W2 + b = y2 → a' * W1 + b' = y1 → a' * W2 + b' = y2 →
      a = a' ∧ b = b' :=
  _root_.LeanPool.SigmaGeometry.two_front_unique
