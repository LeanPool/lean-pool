/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic

import Mathlib.Algebra.Order.Field.Rat

/-! # Vortex core interface: regimes and scaling

Zero width is exactly the sharp point vortex.
Half-width and double-width radii read the same
speed, four fifths of peak, as the reciprocal pair
requires. Joint scaling of coefficient, width, and
radius leaves speed invariant; scaling width and
radius alone divides speed by the scale. Large
width bounds speed and angular rate by their
core-dominated forms. Candidate only, no added
numbers, declared inputs only. Greg D. Partin C19
credited distinctly in the card and
formalization, not a coauthor, no C19 result used.
-/

namespace LeanPool.VortexCoreInterface

public section

theorem speed_zero_width {G r : Rat} (hr : r ≠ 0) :
    speed G 0 r = sharpSpeed G r := by
  change G * r / (r * r + 0 * 0) = G / r
  grind

theorem angular_zero_width {G r : Rat} :
    angular G 0 r = G / (r * r) := by
  simp [angular_def, denom_def]

theorem circFrac_zero_width {r : Rat} (hr : r ≠ 0) :
    circFrac 0 r = 1 := by
  simp [circFrac_def, denom_def, hr]

theorem speed_half_width {G sigma : Rat}
    (hs : 0 < sigma) :
    speed G sigma (sigma / 2)
      = 4 / 5 * peakSpeed G sigma := by
  have hsne := ne_of_gt hs
  have hd : (sigma / 2) * (sigma / 2) + sigma * sigma ≠ 0 := denom_ne_zero hs
  simp only [speed_def, peakSpeed_def, denom_def]
  grind

theorem speed_double_width {G sigma : Rat}
    (hs : 0 < sigma) :
    speed G sigma (2 * sigma)
      = 4 / 5 * peakSpeed G sigma := by
  rw [← speed_half_width hs]
  exact speed_eq_of_product hs (by grind)

private theorem denom_scale (k sigma r : Rat) :
    denom (k * sigma) (k * r) = k * k * denom sigma r := by
  simp only [denom_def]
  grind

theorem speed_joint_scaling {G sigma r k : Rat}
    (hk : k ≠ 0) (hd : denom sigma r ≠ 0) :
    speed (k * G) (k * sigma) (k * r)
      = speed G sigma r := by
  simp only [speed_def, denom_scale]
  grind

theorem speed_radius_scaling {G sigma r k : Rat}
    (hk : k ≠ 0) (hd : denom sigma r ≠ 0) :
    speed G (k * sigma) (k * r)
      = speed G sigma r / k := by
  simp only [speed_def, denom_scale]
  grind

theorem angular_joint_scaling {G sigma r k : Rat}
    (hk : k ≠ 0) (hd : denom sigma r ≠ 0) :
    angular (k * G) (k * sigma) (k * r)
      = angular G sigma r / k := by
  simp only [angular_def, denom_scale]
  grind

theorem partner_scaling {sigma r k : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0) :
    partner (k * sigma) (k * r)
      = k * partner sigma r := by
  change (k * sigma) * (k * sigma) / (k * r)
      = k * (sigma * sigma / r)
  grind

theorem speed_large_width_bound
    {G sigma r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr : 0 ≤ r) :
    speed G sigma r ≤ G * r / (sigma * sigma) := by
  change G * r / denom sigma r
      ≤ G * r / (sigma * sigma)
  rw [div_le_div_of_pos (denom_pos hs)
    (sq_pos_of_pos hs)]
  have hrr : 0 ≤ r * r := sq_nonneg r
  have hGr : 0 ≤ G * r := Rat.mul_nonneg (by grind) hr
  have hmul : G * r * (sigma * sigma)
      ≤ G * r * denom sigma r := by
    apply Rat.mul_le_mul_of_nonneg_left _ hGr
    change sigma * sigma ≤ r * r + sigma * sigma
    grind
  grind

theorem angular_large_width_bound
    {G sigma r : Rat} (hG : 0 < G) (hs : 0 < sigma) :
    angular G sigma r ≤ G / (sigma * sigma) := by
  change G / denom sigma r ≤ G / (sigma * sigma)
  rw [div_le_div_of_pos (denom_pos hs)
    (sq_pos_of_pos hs)]
  have hrr : 0 ≤ r * r := sq_nonneg r
  have hmul : G * (sigma * sigma)
      ≤ G * denom sigma r := by
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
    change sigma * sigma ≤ r * r + sigma * sigma
    grind
  grind

/-! ## Main declarations: regimes -/

theorem core_regimes {G sigma r : Rat}
    (hs : 0 < sigma) (hr : 0 < r) :
    speed G 0 r = sharpSpeed G r
      ∧ angular G 0 r = G / (r * r)
      ∧ circFrac 0 r = 1
      ∧ speed G sigma (sigma / 2)
        = 4 / 5 * peakSpeed G sigma
      ∧ speed G sigma (2 * sigma)
        = 4 / 5 * peakSpeed G sigma
      ∧ speed G sigma (sigma / 2)
        = speed G sigma (2 * sigma) := by
  refine ⟨speed_zero_width (by grind),
    angular_zero_width,
    circFrac_zero_width (by grind),
    speed_half_width hs, speed_double_width hs, ?_⟩
  exact speed_eq_of_product hs (by grind)

theorem scaling_regimes {G sigma r k : Rat}
    (hG : 0 < G) (hs : 0 < sigma) (hr : 0 < r)
    (hk : 0 < k) :
    speed (k * G) (k * sigma) (k * r)
        = speed G sigma r
      ∧ speed G (k * sigma) (k * r)
        = speed G sigma r / k
      ∧ angular (k * G) (k * sigma) (k * r)
        = angular G sigma r / k
      ∧ partner (k * sigma) (k * r)
        = k * partner sigma r
      ∧ speed G sigma r ≤ G * r / (sigma * sigma)
      ∧ angular G sigma r ≤ G / (sigma * sigma) := by
  have hd : denom sigma r ≠ 0 := denom_ne_zero hs
  refine ⟨speed_joint_scaling (by grind) hd,
    speed_radius_scaling (by grind) hd,
    angular_joint_scaling (by grind) hd,
    partner_scaling (by grind) (by grind),
    speed_large_width_bound hG hs (by grind),
    angular_large_width_bound hG hs⟩

end

end VortexCoreInterface

end LeanPool
