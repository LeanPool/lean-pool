/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RocheLimitInterface.Basic

/-! # Roche limit interface: interval readouts

Interval cubed Roche readouts force sharp recovered
width bounds with endpoints attained. A width
interval traps the cubed Roche distance between
the reversed endpoint readouts, because wider
width shrinks the limit. Two systems sharing one
width have overlapping recovered intervals;
disjoint recovered intervals falsify a common
width with errors included. Candidate only, no
added numbers, declared inputs only. Greg D.
Partin C19 credited distinctly in the card and
formalization, not a coauthor, no C19 result used.
-/

namespace LeanPool.RocheLimitInterface

public section

theorem roche_antitone_width_le
    {C P S H s1 s2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (h1 : 0 < s1) (h2 : s1 ≤ s2) :
    rocheCube C P S H s2 ≤ rocheCube C P S H s1 := by
  by_cases he : s1 = s2
  · rw [he]
    grind
  · have hlt := roche_antitone_width hC hP hS hH h1
      (show s1 < s2 by grind)
    grind

theorem recoveredWidth_antitone_readout
    {C P S H y1 y2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (h1 : 0 < y1) (h2 : y1 < y2) :
    recoveredWidth C P S H y2
      < recoveredWidth C P S H y1 := by
  have hnum : 0 < C * P := Rat.mul_pos hC hP
  have hfrac : C * P / (S * y2)
      < C * P / (S * y1) := by
    rw [div_lt_div_of_pos (Rat.mul_pos hS (by grind))
      (Rat.mul_pos hS h1)]
    have key : C * P * (S * y1)
        < C * P * (S * y2) := by
      have h3 : S * y1 < S * y2 :=
        Rat.mul_lt_mul_of_pos_left h2 hS
      exact Rat.mul_lt_mul_of_pos_left h3 hnum
    grind
  show H * (C * P / (S * y2) - 1)
      < H * (C * P / (S * y1) - 1)
  have key := Rat.mul_lt_mul_of_pos_left
    (show C * P / (S * y2) - 1
      < C * P / (S * y1) - 1 by grind) hH
  exact key

theorem recoveredWidth_antitone_readout_le
    {C P S H y1 y2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (h1 : 0 < y1) (h2 : y1 ≤ y2) :
    recoveredWidth C P S H y2
      ≤ recoveredWidth C P S H y1 := by
  by_cases he : y1 = y2
  · rw [he]
    grind
  · have hlt := recoveredWidth_antitone_readout
      hC hP hS hH h1 (show y1 < y2 by grind)
    grind

theorem recoveredWidth_span
    {C P S H y1 y2 : Rat}
    (hS : S ≠ 0) (h1 : y1 ≠ 0) (h2 : y2 ≠ 0) :
    recoveredWidth C P S H y1
        - recoveredWidth C P S H y2
      = H * (C * P / S) * (1 / y1 - 1 / y2) := by
  show H * (C * P / (S * y1) - 1)
      - H * (C * P / (S * y2) - 1)
      = H * (C * P / S) * (1 / y1 - 1 / y2)
  grind

theorem interval_readout_bounds
    {C P S H sigma ylo yhi : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma)
    (hlo : 0 < ylo)
    (h1 : ylo ≤ rocheCube C P S H sigma)
    (h2 : rocheCube C P S H sigma ≤ yhi) :
    recoveredWidth C P S H yhi ≤ sigma
      ∧ sigma ≤ recoveredWidth C P S H ylo
      ∧ recoveredWidth C P S H ylo
          - recoveredWidth C P S H yhi
        = H * (C * P / S) * (1 / ylo - 1 / yhi)
      ∧ recoveredWidth C P S H
            (rocheCube C P S H sigma) = sigma := by
  have hroche := rocheCube_pos hC hP hS hH hs
  have hhi : 0 < yhi := by grind
  have e := recoveredWidth_roche hC hP hS hH hs
  refine ⟨?_, ?_, recoveredWidth_span (by grind)
    (by grind) (by grind), e⟩
  · have hle := recoveredWidth_antitone_readout_le
      hC hP hS hH hroche h2
    rw [e] at hle
    exact hle
  · have hle := recoveredWidth_antitone_readout_le
      hC hP hS hH hlo h1
    rw [e] at hle
    exact hle

theorem interval_width_bounds
    {C P S H sigma s1 s2 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (h1 : 0 < s1)
    (hlo : s1 ≤ sigma) (hhi : sigma ≤ s2) :
    rocheCube C P S H s2 ≤ rocheCube C P S H sigma
      ∧ rocheCube C P S H sigma
          ≤ rocheCube C P S H s1
      ∧ rocheCube C P S H s1 - rocheCube C P S H s2
          = sharpCube C P S
            * (soft H s1 - soft H s2) := by
  have hs : 0 < sigma := by grind
  refine ⟨roche_antitone_width_le hC hP hS hH hs hhi,
    roche_antitone_width_le hC hP hS hH h1 hlo, ?_⟩
  rw [rocheCube_eq_sharp_mul_soft (by grind),
    rocheCube_eq_sharp_mul_soft (by grind)]
  grind

theorem interval_common_width
    {C P S C2 P2 S2 H sigma ylo yhi zlo zhi : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hC2 : 0 < C2) (hP2 : 0 < P2) (hS2 : 0 < S2)
    (hH : 0 < H) (hs : 0 < sigma)
    (hylo : 0 < ylo) (hzlo : 0 < zlo)
    (h1 : ylo ≤ rocheCube C P S H sigma)
    (h2 : rocheCube C P S H sigma ≤ yhi)
    (h3 : zlo ≤ rocheCube C2 P2 S2 H sigma)
    (h4 : rocheCube C2 P2 S2 H sigma ≤ zhi) :
    recoveredWidth C2 P2 S2 H zhi
        ≤ recoveredWidth C P S H ylo
      ∧ recoveredWidth C P S H yhi
          ≤ recoveredWidth C2 P2 S2 H zlo := by
  have b1 := interval_readout_bounds hC hP hS hH hs
    hylo h1 h2
  have b2 := interval_readout_bounds hC2 hP2 hS2 hH hs
    hzlo h3 h4
  constructor <;> grind

theorem interval_disjoint_falsifies
    {C P S C2 P2 S2 H ylo yhi zlo zhi : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hC2 : 0 < C2) (hP2 : 0 < P2) (hS2 : 0 < S2)
    (hH : 0 < H)
    (hylo : 0 < ylo) (hzlo : 0 < zlo)
    (hdis : recoveredWidth C P S H ylo
      < recoveredWidth C2 P2 S2 H zhi) :
    ¬ ∃ sigma : Rat, 0 < sigma
      ∧ ylo ≤ rocheCube C P S H sigma
      ∧ rocheCube C P S H sigma ≤ yhi
      ∧ zlo ≤ rocheCube C2 P2 S2 H sigma
      ∧ rocheCube C2 P2 S2 H sigma ≤ zhi := by
  intro h
  obtain ⟨sigma, hs, h1, h2, h3, h4⟩ := h
  have hover := interval_common_width hC hP hS
    hC2 hP2 hS2 hH hs hylo hzlo h1 h2 h3 h4
  grind
