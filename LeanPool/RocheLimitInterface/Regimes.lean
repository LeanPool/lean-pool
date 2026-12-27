/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RocheLimitInterface.Basic

/-! # Roche limit interface: regimes and scaling

Zero width is exactly sharp, width equal to scale
halves the cubed Roche distance, and large width
traps it below the sharp value times scale over
width. Joint scale-width scaling and joint density
scaling leave the readout invariant; coefficient
scaling is exactly linear. Candidate only, no
added numbers, declared inputs only. Greg D.
Partin C19 credited distinctly in the card and
formalization, not a coauthor, no C19 result used.
-/

namespace LeanPool.RocheLimitInterface

public section

theorem soft_lt_scale_div_width {H sigma : Rat}
    (hH : 0 < H) (hs : 0 < sigma) :
    soft H sigma < H / sigma := by
  show H / (H + sigma) < H / sigma
  rw [div_lt_div_of_pos (by grind) hs]
  have key : H * sigma < H * (H + sigma) := by
    have hpos : 0 < H * H := Rat.mul_pos hH hH
    have e : H * (H + sigma) = H * sigma + H * H := by
      grind
    grind
  grind

theorem roche_large_width_bound
    {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P S H sigma
      < sharpCube C P S * (H / sigma) := by
  rw [rocheCube_eq_sharp_mul_soft (by grind)]
  have hsharp := sharpCube_pos hC hP hS
  exact Rat.mul_lt_mul_of_pos_left
    (soft_lt_scale_div_width hH hs) hsharp

theorem width_regimes {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P S H 0 = sharpCube C P S
      ∧ rocheCube C P S H H = sharpCube C P S / 2
      ∧ soft H H = 1 / 2 ∧ hes H H = 1 / 2
      ∧ soft H 0 = 1 ∧ hes H 0 = 0
      ∧ rocheCube C P S H sigma
          < sharpCube C P S * (H / sigma)
      ∧ 0 < soft H sigma ∧ soft H sigma < 1 := by
  exact ⟨rocheCube_zero_width hH,
    rocheCube_at_scale hH (by grind),
    soft_eq_half_at_scale hH,
    hes_eq_half_at_scale hH,
    soft_zero_width hH, hes_zero_width hH,
    roche_large_width_bound hC hP hS hH hs,
    soft_pos hH hs, soft_lt_one hH hs⟩

theorem roche_density_scaling
    {C P S H sigma t : Rat}
    (hS : S ≠ 0) (ht : t ≠ 0) :
    rocheCube C (t * P) (t * S) H sigma
      = rocheCube C P S H sigma := by
  show C * (t * P) * soft H sigma / (t * S)
      = C * P * soft H sigma / S
  grind

theorem roche_width_scale_scaling
    {C P S H sigma t : Rat}
    (ht : t ≠ 0) (hH : H ≠ 0)
    (hsum : H + sigma ≠ 0) :
    rocheCube C P S (t * H) (t * sigma)
      = rocheCube C P S H sigma := by
  show C * P * soft (t * H) (t * sigma) / S
      = C * P * soft H sigma / S
  rw [soft_scaling t H sigma ht hH hsum]

theorem roche_coefficient_scaling
    {C P S H sigma t : Rat} :
    rocheCube (t * C) P S H sigma
      = t * rocheCube C P S H sigma := by
  by_cases hS : S = 0
  · show (t * C) * P * soft H sigma / S
        = t * (C * P * soft H sigma / S)
    rw [hS]
    grind
  · show (t * C) * P * soft H sigma / S
        = t * (C * P * soft H sigma / S)
    grind

theorem scaling_regimes
    {C P S H sigma t : Rat}
    (hS : 0 < S) (hH : 0 < H) (hs : 0 < sigma)
    (ht : 0 < t) :
    rocheCube C (t * P) (t * S) H sigma
        = rocheCube C P S H sigma
      ∧ rocheCube C P S (t * H) (t * sigma)
          = rocheCube C P S H sigma
      ∧ rocheCube (t * C) P S H sigma
          = t * rocheCube C P S H sigma
      ∧ soft (t * H) (t * sigma) = soft H sigma := by
  exact ⟨roche_density_scaling (by grind) (by grind),
    roche_width_scale_scaling (by grind) (by grind)
      (by grind),
    roche_coefficient_scaling,
    soft_scaling t H sigma (by grind) (by grind)
      (by grind)⟩
