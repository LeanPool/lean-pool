/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowT.Analysis
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowT.Horner

/-! # The cleared maximum-duration face numerator -/

@[expose] public section

namespace SmoothedOctagon

/-- The coefficients in `j` of the cleared maximum-duration numerator `P(h, j)`. -/
def nltPqL {R : Type*} [CommRing R] (h : R) : List R :=
  [(12 * h ^ 2 - 22762 * h ^ 3 - 38304 * h ^ 4 + 80212 * h ^ 5 + 116136 * h ^ 6 - 578049
    * h ^ 7 - 1754001 * h ^ 8 - 2140842 * h ^ 9 - 1430898 * h ^ 10 - 552873 * h ^ 11 - 118887
    * h ^ 12 - 11628 * h ^ 13 : R),
   (-2408 * h + 110558 * h ^ 2 + 97600 * h ^ 3 + 945162 * h ^ 4 + 3769971 * h ^ 5 + 4134198
     * h ^ 6 - 2453427 * h ^ 7 - 10074486 * h ^ 8 - 10564929 * h ^ 9 - 5810568 * h ^ 10
     - 1841121 * h ^ 11 - 322434 * h ^ 12 - 23256 * h ^ 13 : R),
   (12 - 21350 * h + 62196 * h ^ 2 - 2055456 * h ^ 3 + 2684664 * h ^ 4 + 20680851 * h ^ 5
     + 26170965 * h ^ 6 + 4415583 * h ^ 7 - 16639725 * h ^ 8 - 16544076 * h ^ 9 - 7261710
     * h ^ 10 - 1675542 * h ^ 11 - 170136 * h ^ 12 : R),
   (-42798 + 570408 * h - 1856220 * h ^ 2 - 18016574 * h ^ 3 - 5750376 * h ^ 4 + 53365412
     * h ^ 5 + 77418402 * h ^ 6 + 36992574 * h ^ 7 - 1386072 * h ^ 8 - 7462464 * h ^ 9
     - 2762316 * h ^ 10 - 399024 * h ^ 11 : R),
   (-479468 + 5559084 * h - 2262932 * h ^ 2 - 52062067 * h ^ 3 - 31873443 * h ^ 4 + 80610387
     * h ^ 5 + 123127329 * h ^ 6 + 67169508 * h ^ 7 + 16571034 * h ^ 8 + 1631064 * h ^ 9
     - 93024 * h ^ 10 : R),
   (-2643022 + 20052419 * h + 12903858 * h ^ 2 - 74774025 * h ^ 3 - 59330232 * h ^ 4
     + 65560812 * h ^ 5 + 100739844 * h ^ 6 + 48612174 * h ^ 7 + 11265012 * h ^ 8 + 1153008
     * h ^ 9 : R),
   (-8786580 + 36875433 * h + 41708145 * h ^ 2 - 62851071 * h ^ 3 - 70519173 * h ^ 4
     + 14474358 * h ^ 5 + 35225268 * h ^ 6 + 13355964 * h ^ 7 + 2044080 * h ^ 8 : R),
   (-18285880 + 37322168 * h + 53759262 * h ^ 2 - 36739830 * h ^ 3 - 57636612 * h ^ 4
     - 14090832 * h ^ 5 + 1718016 * h ^ 6 + 1008576 * h ^ 7 : R),
   (-23855858 + 21566391 * h + 39183213 * h ^ 2 - 15939723 * h ^ 3 - 27429555 * h ^ 4
     - 8688660 * h ^ 5 - 935136 * h ^ 6 : R),
   (-19296978 + 8913549 * h + 19369812 * h ^ 2 - 3696549 * h ^ 3 - 6431010 * h ^ 4 - 1570392
     * h ^ 5 : R),
   (-9383466 + 4241574 * h + 6422994 * h ^ 2 - 435318 * h ^ 3 - 845784 * h ^ 4 : R),
   (-2427636 + 1677000 * h + 919548 * h ^ 2 - 168912 * h ^ 3 : R),
   (-210936 + 210936 * h : R)]

/-- **The cleared face numerator**: `6 d⁶ S = W² P` on `q = W/d`. -/
theorem nlt_Pq_eq (h j : ℝ) :
    6 * nltSt0 ((1 - h) / 2) (h + j) * (h - j) ^ 0 * (1 + 2 * j) ^ 6 + 6 * nltSt1 ((1 - h)
      / 2) (h + j) * (h - j) ^ 1 * (1 + 2 * j) ^ 5 + 6 * nltSt2 ((1 - h) / 2) (h + j) * (h
      - j) ^ 2 * (1 + 2 * j) ^ 4 + 6 * nltSt3 ((1 - h) / 2) (h + j) * (h - j) ^ 3 * (1 + 2
      * j) ^ 3 + 6 * nltSt4 ((1 - h) / 2) (h + j) * (h - j) ^ 4 * (1 + 2 * j) ^ 2 + 6
      * nltSt5 ((1 - h) / 2) (h + j) * (h - j) ^ 5 * (1 + 2 * j) ^ 1 + 6 * nltSt6 ((1 - h)
      / 2) (h + j) * (h - j) ^ 6 * (1 + 2 * j) ^ 0 = (1 + h + j) ^ 2 * polyHorner (nltPqL h) j := by
  rw [nlt_St_h0, nlt_St_h1, nlt_St_h2, nlt_St_h3, nlt_St_h4, nlt_St_h5, nlt_St_h6]
  simp only [nltL0, nltL1, nltL2, nltL3, nltL4, nltL5, nltL6, nltPqL, polyHorner]
  ring

end SmoothedOctagon
