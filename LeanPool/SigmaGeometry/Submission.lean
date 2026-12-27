/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.SigmaGeometry.Imports

namespace LeanPool.SigmaGeometry

challenge_pair

theorem gap_factor_challenge : xiSqCandidate / tangentRatio = 19 / 2 := gap_factor

theorem face_count_fraction_eq_candidate_challenge : (faceDirs.length : Rat) / siteDirs.length = xiSqCandidate := face_count_fraction_eq_candidate

theorem weighted_face_share_challenge : sumOver shellWeight faceDirs / sumOver shellWeight siteDirs
      = 1 / 2 := weighted_face_share

theorem weighted_eq_count_iff_mean_challenge {w a W n : Rat}
    (ha : 0 < a) (hW : 0 < W) (hn : 0 < n) :
    weightedShare w a W = countShare a n ↔ w = W / n := weighted_eq_count_iff_mean ha hW hn

theorem twoClass_eq_count_iff_challenge {wf we a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hwf : 0 < wf) (hwe : 0 < we) :
    twoClassShare wf we a b = countShare a (a + b) ↔ wf = we := twoClass_eq_count_iff ha hb hwf hwe

theorem interpShare_eq_candidate_iff_challenge {s : Rat} (hs : 0 ≤ s) :
    interpShare s = 6 / 19 ↔ s = 0 := interpShare_eq_candidate_iff hs

theorem sector_ratio_le_tangent_challenge (rho p : Rat)
    (hr : 0 < rho) (hp : 0 ≤ p) :
    sectorRatio rho p ≤ tangentRatio := sector_ratio_le_tangent rho p hr hp

theorem sector_ratio_lt_candidate_challenge (rho p : Rat)
    (hr : 0 < rho) (hp : 0 ≤ p) :
    sectorRatio rho p < xiSqCandidate := sector_ratio_lt_candidate rho p hr hp

theorem compensated_eq_candidate_impossible_challenge {rho S0 : Rat}
    (hr : 0 < rho) (hS : rho ≤ S0) :
    (12 * rho / 361) / S0 ≠ 6 / 19 := compensated_eq_candidate_impossible hr hS

theorem stiffness_forced_iff_challenge (k : Rat) :
    k / 361 = 6 / 19 ↔ k = 114 := stiffness_forced_iff k

theorem mass_sq_forced_iff_challenge (m : Rat) (hm : m ≠ 0) :
    12 / m = 6 / 19 ↔ m = 38 := mass_sq_forced_iff m hm

theorem softened_ratio_forced_iff_challenge {w : Rat} (hw : w < 361) :
    12 / (361 - w) = 6 / 19 ↔ w = 323 := softened_ratio_forced_iff hw

theorem xi_bounds_of_sq_eq_challenge {xi : Rat} (hxi : 0 ≤ xi)
    (h : xi * xi = xiSqCandidate) :
    5619 / 10000 < xi ∧ xi < 5620 / 10000 := xi_bounds_of_sq_eq hxi h

theorem sigma_sector_below_candidate_challenge {xiT xiC : Rat}
    (hT : xiT < 1824 / 10000) (hC : 5619 / 10000 < xiC) :
    sigmaScaled xiT < sigmaScaled xiC := sigma_sector_below_candidate hT hC

theorem rSharp_eq_3pct_iff_challenge {z : Rat} (hz : 0 < z) :
    rSharp z = 3 / 100 ↔ z = 103 / 97 := rSharp_eq_3pct_iff hz

theorem carbon_spacing_bounds_challenge {a : Rat} (ha : 0 ≤ a)
    (h : a * a * a = 20975 / 10000) :
    128 / 100 < a ∧ a < 129 / 100 := carbon_spacing_bounds ha h

theorem two_front_unique_challenge {a b a' b' W1 W2 y1 y2 : Rat}
    (hW : W1 ≠ W2)
    (h1 : a * W1 + b = y1) (h2 : a * W2 + b = y2)
    (h1' : a' * W1 + b' = y1) (h2' : a' * W2 + b' = y2) :
    a = a' ∧ b = b' := two_front_unique hW h1 h2 h1' h2'

end LeanPool.SigmaGeometry
