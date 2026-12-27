/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic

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
  show G * r / (r * r + 0 * 0) = G / r
  grind

theorem angular_zero_width {G r : Rat} (_hr : r ≠ 0) :
    angular G 0 r = G / (r * r) := by
  show G / (r * r + 0 * 0) = G / (r * r)
  grind

theorem circFrac_zero_width {r : Rat} (_hr : r ≠ 0) :
    circFrac 0 r = 1 := by
  show r * r / (r * r + 0 * 0) = 1
  grind

theorem speed_half_width {G sigma : Rat}
    (hs : 0 < sigma) :
    speed G sigma (sigma / 2)
      = 4 / 5 * peakSpeed G sigma := by
  have hsne : sigma ≠ 0 := by grind
  have hd : (sigma / 2) * (sigma / 2)
      + sigma * sigma ≠ 0 := by
    have hpos : 0 < sigma * sigma := sq_pos_of_pos hs
    have hnn : 0 ≤ (sigma / 2) * (sigma / 2) :=
      sq_nonneg (sigma / 2)
    grind
  show G * (sigma / 2)
        / ((sigma / 2) * (sigma / 2) + sigma * sigma)
      = 4 / 5 * (G / (2 * sigma))
  grind

theorem speed_double_width {G sigma : Rat}
    (hs : 0 < sigma) :
    speed G sigma (2 * sigma)
      = 4 / 5 * peakSpeed G sigma := by
  have hsne : sigma ≠ 0 := by grind
  have hd : (2 * sigma) * (2 * sigma)
      + sigma * sigma ≠ 0 := by
    have hpos : 0 < sigma * sigma := sq_pos_of_pos hs
    have hnn : 0 ≤ (2 * sigma) * (2 * sigma) :=
      sq_nonneg (2 * sigma)
    grind
  show G * (2 * sigma)
        / ((2 * sigma) * (2 * sigma) + sigma * sigma)
      = 4 / 5 * (G / (2 * sigma))
  grind

theorem speed_joint_scaling {G sigma r k : Rat}
    (hk : k ≠ 0) (hd : denom sigma r ≠ 0) :
    speed (k * G) (k * sigma) (k * r)
      = speed G sigma r := by
  have hd2 : (k * r) * (k * r)
      + (k * sigma) * (k * sigma) ≠ 0 := by
    have hden : denom sigma r
        = r * r + sigma * sigma := rfl
    grind
  have hd3 : r * r + sigma * sigma ≠ 0 := by
    have hden : denom sigma r
        = r * r + sigma * sigma := rfl
    grind
  show (k * G) * (k * r)
        / ((k * r) * (k * r) + (k * sigma) * (k * sigma))
      = G * r / (r * r + sigma * sigma)
  grind

theorem speed_radius_scaling {G sigma r k : Rat}
    (hk : k ≠ 0) (hd : denom sigma r ≠ 0) :
    speed G (k * sigma) (k * r)
      = speed G sigma r / k := by
  have hd2 : (k * r) * (k * r)
      + (k * sigma) * (k * sigma) ≠ 0 := by
    have hden : denom sigma r
        = r * r + sigma * sigma := rfl
    grind
  have hd3 : r * r + sigma * sigma ≠ 0 := by
    have hden : denom sigma r
        = r * r + sigma * sigma := rfl
    grind
  show G * (k * r)
        / ((k * r) * (k * r) + (k * sigma) * (k * sigma))
      = (G * r / (r * r + sigma * sigma)) / k
  grind

theorem angular_joint_scaling {G sigma r k : Rat}
    (hk : k ≠ 0) (hd : denom sigma r ≠ 0) :
    angular (k * G) (k * sigma) (k * r)
      = angular G sigma r / k := by
  have hd2 : (k * r) * (k * r)
      + (k * sigma) * (k * sigma) ≠ 0 := by
    have hden : denom sigma r
        = r * r + sigma * sigma := rfl
    grind
  have hd3 : r * r + sigma * sigma ≠ 0 := by
    have hden : denom sigma r
        = r * r + sigma * sigma := rfl
    grind
  show (k * G)
        / ((k * r) * (k * r) + (k * sigma) * (k * sigma))
      = (G / (r * r + sigma * sigma)) / k
  grind

theorem partner_scaling {sigma r k : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0) :
    partner (k * sigma) (k * r)
      = k * partner sigma r := by
  show (k * sigma) * (k * sigma) / (k * r)
      = k * (sigma * sigma / r)
  grind

theorem speed_large_width_bound
    {G sigma r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hr : 0 ≤ r) :
    speed G sigma r ≤ G * r / (sigma * sigma) := by
  show G * r / denom sigma r
      ≤ G * r / (sigma * sigma)
  rw [div_le_div_of_pos (denom_pos hs)
    (sq_pos_of_pos hs)]
  have hrr : 0 ≤ r * r := sq_nonneg r
  have hGr : 0 ≤ G * r := Rat.mul_nonneg (by grind) hr
  have hmul : G * r * (sigma * sigma)
      ≤ G * r * denom sigma r := by
    apply Rat.mul_le_mul_of_nonneg_left _ hGr
    show sigma * sigma ≤ r * r + sigma * sigma
    grind
  grind

theorem angular_large_width_bound
    {G sigma r : Rat} (hG : 0 < G) (hs : 0 < sigma) :
    angular G sigma r ≤ G / (sigma * sigma) := by
  show G / denom sigma r ≤ G / (sigma * sigma)
  rw [div_le_div_of_pos (denom_pos hs)
    (sq_pos_of_pos hs)]
  have hrr : 0 ≤ r * r := sq_nonneg r
  have hmul : G * (sigma * sigma)
      ≤ G * denom sigma r := by
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
    show sigma * sigma ≤ r * r + sigma * sigma
    grind
  grind

/-! ## Main declarations: regimes -/

theorem core_regimes {G sigma r : Rat}
    (hs : 0 < sigma) (_hr : 0 < r) :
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
    angular_zero_width (by grind),
    circFrac_zero_width (by grind),
    speed_half_width hs, speed_double_width hs, ?_⟩
  rw [speed_half_width hs, speed_double_width hs]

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
