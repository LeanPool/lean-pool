/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RocheLimitInterface.Basic

/-! # Roche limit interface: attainment

Wide enough width drives the cubed Roche distance
below every tolerance and keeps a satellite intact
at every declared cubed distance. Exact arrival at
zero, at the sharp limit, or at unit softening is
obstructed at finite positive width. Driven width,
driven satellite density, and driven coefficient
attain declared targets uniquely. Candidate only,
no added numbers, declared inputs only. Greg D.
Partin C19 credited distinctly in the card and
formalization, not a coauthor, no C19 result used.
-/

namespace LeanPool.RocheLimitInterface

public section

theorem exists_width_roche_lt
    {C P S H tol : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (htol : 0 < tol) :
    ∃ sigma : Rat, 0 < sigma
      ∧ rocheCube C P S H sigma < tol := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (H * (C * P / (S * tol) - 1))
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  refine ⟨((n + 1 : Nat) : Rat), ?_, ?_⟩
  · rw [hcast]
    have hnn := nat_cast_nonneg n
    grind
  · have hnpos : (0 : Rat) < ((n + 1 : Nat) : Rat) := by
      rw [hcast]
      have hnn := nat_cast_nonneg n
      grind
    have hthresh : H * (C * P / (S * tol) - 1)
        < ((n + 1 : Nat) : Rat) := by
      rw [hcast]
      grind
    exact (width_threshold_intact hC hP hS hH
      hnpos htol).mpr hthresh

theorem tolerance_attainment
    {C P S H tol x : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (htol : 0 < tol) (hx : 0 < x) :
    (∃ sigma : Rat, 0 < sigma
        ∧ rocheCube C P S H sigma < tol)
      ∧ (∃ sigma : Rat, 0 < sigma
          ∧ 0 < margin C P S H sigma x) := by
  refine ⟨exists_width_roche_lt hC hP hS hH htol, ?_⟩
  obtain ⟨sigma, hs, hlt⟩ :=
    exists_width_roche_lt hC hP hS hH hx
  exact ⟨sigma, hs, margin_pos_iff.mpr hlt⟩

theorem finite_arrival_obstruction
    {C P S H sigma : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) :
    rocheCube C P S H sigma ≠ 0
      ∧ rocheCube C P S H sigma ≠ sharpCube C P S
      ∧ soft H sigma ≠ 1
      ∧ hes H sigma ≠ 1
      ∧ 0 < rocheCube C P S H sigma
      ∧ rocheCube C P S H sigma < sharpCube C P S := by
  have hpos := rocheCube_pos hC hP hS hH hs
  have hlt := rocheCube_lt_sharp hC hP hS hH hs
  refine ⟨by grind, by grind, ?_, ?_, hpos, hlt⟩
  · have := soft_lt_one hH hs; grind
  · have := hes_lt_one hH hs; grind

theorem recoveredWidth_pos_of_target
    {C P S H y : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hy : 0 < y)
    (hlt : y < sharpCube C P S) :
    0 < recoveredWidth C P S H y := by
  have hfrac : 1 < C * P / (S * y) := by
    rw [Rat.lt_div_iff (Rat.mul_pos hS hy)]
    have h2 : y * S < C * P := by
      have h3 : y < C * P / S := hlt
      rw [Rat.lt_div_iff hS] at h3
      grind
    grind
  show 0 < H * (C * P / (S * y) - 1)
  exact Rat.mul_pos hH (by grind)

theorem roche_at_recoveredWidth
    {C P S H y : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hy : 0 < y)
    (hlt : y < sharpCube C P S) :
    rocheCube C P S H (recoveredWidth C P S H y)
      = y := by
  have hrec := recoveredWidth_pos_of_target
    hC hP hS hH hy hlt
  have hne1 : H + recoveredWidth C P S H y ≠ 0 := by
    grind
  have hne2 : S ≠ 0 := by grind
  have hne3 : C ≠ 0 := by grind
  have hne4 : P ≠ 0 := by grind
  have hne5 : H ≠ 0 := by grind
  have hne6 : y ≠ 0 := by grind
  show C * P * (H
      / (H + H * (C * P / (S * y) - 1))) / S = y
  grind

theorem driven_satellite_attains
    {C P H sigma y : Rat}
    (hC : 0 < C) (hP : 0 < P)
    (hH : 0 < H) (hs : 0 < sigma) (hy : 0 < y) :
    rocheCube C P (C * P * soft H sigma / y)
        H sigma = y
      ∧ 0 < C * P * soft H sigma / y := by
  have hnum : 0 < C * P * soft H sigma :=
    Rat.mul_pos (Rat.mul_pos hC hP) (soft_pos hH hs)
  constructor
  · show C * P * soft H sigma
        / (C * P * soft H sigma / y) = y
    have hne1 : C * P * soft H sigma ≠ 0 := by grind
    have hne2 : y ≠ 0 := by grind
    grind
  · exact div_pos_of_pos_of_pos hnum hy

theorem driven_coefficient_attains
    {P S H sigma y : Rat}
    (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hy : 0 < y) :
    rocheCube (y * S / (P * soft H sigma)) P S
        H sigma = y
      ∧ 0 < y * S / (P * soft H sigma) := by
  have hsoft := soft_pos hH hs
  constructor
  · show (y * S / (P * soft H sigma)) * P
        * soft H sigma / S = y
    have hne1 : P ≠ 0 := by grind
    have hne2 : S ≠ 0 := by grind
    have hne3 : soft H sigma ≠ 0 := by grind
    grind
  · exact div_pos_of_pos_of_pos
      (Rat.mul_pos hy hS) (Rat.mul_pos hP hsoft)

theorem driven_attainment
    {C P S H sigma y : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hy : 0 < y)
    (hlt : y < sharpCube C P S) :
    (0 < recoveredWidth C P S H y
      ∧ rocheCube C P S H
          (recoveredWidth C P S H y) = y)
      ∧ rocheCube C P (C * P * soft H sigma / y)
            H sigma = y
      ∧ rocheCube (y * S / (P * soft H sigma)) P S
            H sigma = y := by
  exact ⟨⟨recoveredWidth_pos_of_target
      hC hP hS hH hy hlt,
    roche_at_recoveredWidth hC hP hS hH hy hlt⟩,
    (driven_satellite_attains hC hP hH hs hy).1,
    (driven_coefficient_attains hP hS hH hs hy).1⟩
