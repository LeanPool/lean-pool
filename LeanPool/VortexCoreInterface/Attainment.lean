/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vortex core interface: attainment

Wide enough core drives speed, angular rate, and
peak speed below every declared tolerance. Exact
arrival at the sharp point-vortex speed, at zero
angular rate, or at unit circulation fraction is
obstructed at every finite positive width. Driven
coefficient, driven width, and the reciprocal
partner attain their targets, with uniqueness
where the readout identifies the driver. Candidate
only, no added numbers, declared inputs only.
Greg D. Partin C19 credited distinctly in the card
and formalization, not a coauthor, no C19 result
used.
-/

namespace LeanPool.VortexCoreInterface

public section

theorem speed_below_of_wide {G sigma r tol : Rat}
    (hr : 0 < r) (htol : 0 < tol)
    (hwide : G * r / tol < sigma * sigma) :
    speed G sigma r < tol := by
  change G * r / denom sigma r < tol
  rw [div_lt_iff_of_pos (denom_pos_of_radius hr)]
  have h2 : G * r < tol * (sigma * sigma) := by
    have h3 : G * r / tol < sigma * sigma := hwide
    rw [div_lt_iff_of_pos htol] at h3
    grind
  have hrr : 0 ≤ r * r := sq_nonneg r
  have hmul : 0 ≤ tol * (r * r) :=
    Rat.mul_nonneg (by grind) hrr
  change G * r < tol * (r * r + sigma * sigma)
  grind

private theorem lt_add_one_square {q : Rat} (hq : 0 ≤ q) :
    q < (q + 1) * (q + 1) := by
  have h := sq_nonneg q
  nlinarith

theorem exists_width_speed_below
    {G r tol : Rat} (hG : 0 < G) (hr : 0 < r)
    (htol : 0 < tol) :
    ∃ sigma : Rat, 0 < sigma ∧ speed G sigma r < tol := by
  let quotient := G * r / tol
  have hq : 0 ≤ quotient := (div_pos_of_pos_of_pos (Rat.mul_pos hG hr) htol).le
  exact ⟨quotient + 1, by linarith, speed_below_of_wide hr htol (lt_add_one_square hq)⟩

theorem exists_width_angular_below
    {G r tol : Rat} (hG : 0 < G) (htol : 0 < tol) :
    ∃ sigma : Rat, 0 < sigma ∧ angular G sigma r < tol := by
  let quotient := G / tol
  have hq : 0 ≤ quotient := (div_pos_of_pos_of_pos hG htol).le
  have hs : 0 < quotient + 1 := by linarith
  have hwide := lt_add_one_square hq
  refine ⟨quotient + 1, hs, ?_⟩
  rw [angular_def, div_lt_iff_of_pos (denom_pos hs), mul_comm tol,
    ← div_lt_iff_of_pos htol, denom_def]
  linarith [sq_nonneg r]

theorem exists_width_peak_below
    {G tol : Rat} (hG : 0 < G) (htol : 0 < tol) :
    ∃ sigma : Rat, 0 < sigma ∧ peakSpeed G sigma < tol := by
  have hdouble : 0 < 2 * tol := by positivity
  let quotient := G / (2 * tol)
  have hq : 0 < quotient := div_pos_of_pos_of_pos hG hdouble
  have hs : 0 < quotient + 1 := by linarith
  refine ⟨quotient + 1, hs, ?_⟩
  have htwo : 0 < 2 * (quotient + 1) := by positivity
  rw [peakSpeed_def, div_lt_iff_of_pos htwo]
  have hlt : G < (quotient + 1) * (2 * tol) :=
    (div_lt_iff_of_pos hdouble).mp (by linarith)
  linarith only [show (quotient + 1) * (2 * tol) = tol * (2 * (quotient + 1)) by ring, hlt]

theorem driven_coefficient_attains
    {sigma r t : Rat} (hs : 0 < sigma)
    (hr : 0 < r) :
    ∃ G : Rat, speed G sigma r = t
      ∧ ∀ G2 : Rat, speed G2 sigma r = t → G2 = G := by
  refine ⟨t * denom sigma r / r, ?_, ?_⟩
  · have hd : denom sigma r ≠ 0 := denom_ne_zero hs
    have hrne : r ≠ 0 := by grind
    change (t * denom sigma r / r) * r / denom sigma r
        = t
    grind
  · intro G2 h2
    have hd : denom sigma r ≠ 0 := denom_ne_zero hs
    have hrne : r ≠ 0 := by grind
    have he : G2 * r / denom sigma r = t := h2
    grind

theorem driven_width_peak_attains
    {G t : Rat} (hG : 0 < G) (ht : 0 < t) :
    ∃ sigma : Rat, 0 < sigma
      ∧ peakSpeed G sigma = t
      ∧ ∀ s2 : Rat, 0 < s2
        → peakSpeed G s2 = t → s2 = sigma := by
  refine ⟨G / (2 * t), ?_, ?_, ?_⟩
  · exact div_pos_of_pos_of_pos hG (by grind)
  · have hGne : G ≠ 0 := by grind
    have htne : t ≠ 0 := by grind
    change G / (2 * (G / (2 * t))) = t
    grind
  · intro s2 hs2 h2
    have hGne : G ≠ 0 := by grind
    have htne : t ≠ 0 := by grind
    have hs2ne : s2 ≠ 0 := by grind
    have he : G / (2 * s2) = t := h2
    grind

theorem peak_radius_unique
    {G sigma : Rat} (hG : 0 < G) (hs : 0 < sigma) :
    ∃ r : Rat, 0 < r
      ∧ speed G sigma r = peakSpeed G sigma
      ∧ ∀ r2 : Rat, 0 ≤ r2
        → speed G sigma r2 = peakSpeed G sigma
        → r2 = r := by
  refine ⟨sigma, hs, speed_at_peak hs, ?_⟩
  intro r2 _ h2
  exact (speed_eq_peak_iff hG hs).mp h2

/-! ## Main declarations: attainment -/

theorem tolerance_attainment {G r tol : Rat}
    (hG : 0 < G) (hr : 0 < r) (htol : 0 < tol) :
    (∃ sigma : Rat, 0 < sigma
      ∧ speed G sigma r < tol)
      ∧ (∃ sigma : Rat, 0 < sigma
        ∧ angular G sigma r < tol)
      ∧ (∃ sigma : Rat, 0 < sigma
        ∧ peakSpeed G sigma < tol) := by
  exact ⟨exists_width_speed_below hG hr htol,
    exists_width_angular_below hG htol,
    exists_width_peak_below hG htol⟩

theorem finite_arrival_obstruction
    {G sigma r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr : 0 < r) :
    speed G sigma r ≠ sharpSpeed G r
      ∧ angular G sigma r ≠ 0
      ∧ peakSpeed G sigma ≠ 0
      ∧ speed G sigma r ≠ 0
      ∧ circFrac sigma r ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlt := speed_lt_sharp hG hs hr
    grind
  · have hpos : 0 < angular G sigma r := angular_pos hG hs
    grind
  · have hpos : 0 < peakSpeed G sigma :=
      div_pos_of_pos_of_pos hG (by grind)
    grind
  · have hpos := speed_pos hG hs hr
    grind
  · have hlt : circFrac sigma r < 1 := circFrac_lt_one hs
    grind

theorem driven_attainment {G sigma r t : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (hr : 0 < r)
    (ht : 0 < t) :
    (∃ G2 : Rat, speed G2 sigma r = t
      ∧ ∀ G3 : Rat, speed G3 sigma r = t → G3 = G2)
      ∧ (∃ s2 : Rat, 0 < s2
        ∧ peakSpeed G s2 = t
        ∧ ∀ s3 : Rat, 0 < s3
          → peakSpeed G s3 = t → s3 = s2)
      ∧ speed G sigma (partner sigma r)
        = speed G sigma r
      ∧ (∃ r2 : Rat, 0 < r2
        ∧ speed G sigma r2 = peakSpeed G sigma) := by
  obtain ⟨G2, hG2, hG2u⟩ :=
    driven_coefficient_attains hs hr
  obtain ⟨s2, hs2, hs2eq, hs2u⟩ :=
    driven_width_peak_attains hG ht
  obtain ⟨r2, hr2, hr2eq, _⟩ :=
    peak_radius_unique hG hs
  exact ⟨⟨G2, hG2, hG2u⟩, ⟨s2, hs2, hs2eq, hs2u⟩,
    speed_partner hs (by grind), ⟨r2, hr2, hr2eq⟩⟩

end

end VortexCoreInterface

end LeanPool
