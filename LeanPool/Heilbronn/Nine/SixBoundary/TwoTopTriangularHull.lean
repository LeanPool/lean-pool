/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.SixBoundary.SixBCommon

/-! # The hull heptagon `A, B, C, D, X, F, H` of the triangular two-top case

Generated: the hull triangles are nonnegative linear combinations of products of the sign data
`Hull` (linarith hints found by linear programming); the least area makes them strictly
positive. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopTriangular

open SixRadial SixBoundary

/-- The sign data of the hull. -/
structure Hull (a h b c d f xx xy : ℝ) : Prop where
  ha : 0 ≤ a
  hha : 0 ≤ -a + h
  hh1 : 0 ≤ 1 - h
  hb : 0 ≤ b
  hcb : 0 ≤ -b + c
  hc1 : 0 ≤ 1 - c
  hda : 0 ≤ -a + d
  hhd : 0 ≤ -d + h
  hfb : 0 ≤ -b + f
  hcf : 0 ≤ c - f
  hxf : 0 ≤ -f + xx
  hx1 : 0 ≤ 1 - xx
  hxd : 0 ≤ -d + xy
  hxy1 : 0 ≤ 1 - xy
  hDXF : 0 ≤ (1 - d)*(-f + xx) - (1 - f)*(1 - xy)

/-- The hull polygon. -/
def heptV (a h b c d f xx xy : ℝ) : Fin 7 → Point :=
  ![(0, a), (b, 0), (c, 0), (1, d), (xx, xy), (f, 1), (0, h)]

variable {a h b c d f xx xy : ℝ}

theorem Hull.t012 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (b, 0) (c, 0) := by
  simp only [sarea]
  linarith [mul_nonneg H.ha H.hcb]

theorem Hull.t013 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (b, 0) (1, d) := by
  simp only [sarea]
  linarith [H.ha, mul_nonneg H.hb H.hda]

theorem Hull.t014 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (b, 0) (xx, xy) := by
  simp only [sarea]
  linarith [mul_nonneg H.ha H.hb, mul_nonneg H.ha H.hfb, mul_nonneg H.ha H.hxf, mul_nonneg H.hb
      H.hda, mul_nonneg H.hb H.hxd]

theorem Hull.t015 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (b, 0) (f, 1) := by
  simp only [sarea]
  linarith [H.hb, mul_nonneg H.ha H.hfb]

theorem Hull.t016 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (b, 0) (0, h) := by
  simp only [sarea]
  linarith [mul_nonneg H.hha H.hb]

theorem Hull.t023 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (c, 0) (1, d) := by
  simp only [sarea]
  linarith [H.ha, mul_nonneg H.hb H.hda, mul_nonneg H.hcb H.hda]

theorem Hull.t024 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (c, 0) (xx, xy) := by
  simp only [sarea]
  linarith [mul_nonneg H.ha H.hb, mul_nonneg H.ha H.hfb, mul_nonneg H.ha H.hxf, mul_nonneg H.hb
      H.hda, mul_nonneg H.hb H.hxd, mul_nonneg H.hcb H.hda, mul_nonneg H.hcb H.hxd]

theorem Hull.t025 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (c, 0) (f, 1) := by
  simp only [sarea]
  linarith [H.hb, H.hfb, mul_nonneg H.hha H.hcf, mul_nonneg H.hh1 H.hcf]

theorem Hull.t026 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (c, 0) (0, h) := by
  simp only [sarea]
  linarith [mul_nonneg H.hha H.hb, mul_nonneg H.hha H.hcb]

theorem Hull.t034 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (1, d) (xx, xy) := by
  simp only [sarea]
  linarith [H.hxd, mul_nonneg H.hda H.hx1]

theorem Hull.t035 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (1, d) (f, 1) := by
  simp only [sarea]
  linarith [H.hh1, H.hhd, mul_nonneg H.hda H.hxf, mul_nonneg H.hda H.hx1]

theorem Hull.t036 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (1, d) (0, h) := by
  simp only [sarea]
  linarith [H.hha]

theorem Hull.t045 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (xx, xy) (f, 1) := by
  simp only [sarea]
  linarith [H.hxy1, H.hDXF, mul_nonneg H.hda H.hxf]

theorem Hull.t046 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (xx, xy) (0, h) := by
  simp only [sarea]
  linarith [mul_nonneg H.hha H.hb, mul_nonneg H.hha H.hfb, mul_nonneg H.hha H.hxf]

theorem Hull.t056 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (0, a) (f, 1) (0, h) := by
  simp only [sarea]
  linarith [mul_nonneg H.hha H.hb, mul_nonneg H.hha H.hfb]

theorem Hull.t123 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (c, 0) (1, d) := by
  simp only [sarea]
  linarith [mul_nonneg H.ha H.hcb, mul_nonneg H.hcb H.hda]

theorem Hull.t124 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (c, 0) (xx, xy) := by
  simp only [sarea]
  linarith [mul_nonneg H.ha H.hcb, mul_nonneg H.hcb H.hda, mul_nonneg H.hcb H.hxd]

theorem Hull.t125 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (c, 0) (f, 1) := by
  simp only [sarea]
  linarith [H.hcb]

theorem Hull.t126 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (c, 0) (0, h) := by
  simp only [sarea]
  linarith [mul_nonneg H.ha H.hcb, mul_nonneg H.hha H.hcb]

theorem Hull.t134 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (1, d) (xx, xy) := by
  simp only [sarea]
  linarith [H.hx1, H.hDXF, mul_nonneg H.hfb H.hxd]

theorem Hull.t135 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (1, d) (f, 1) := by
  simp only [sarea]
  linarith [H.hxf, H.hx1, mul_nonneg H.hh1 H.hfb, mul_nonneg H.hhd H.hfb]

theorem Hull.t136 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (1, d) (0, h) := by
  simp only [sarea]
  linarith [H.ha, H.hda, mul_nonneg H.hcb H.hhd, mul_nonneg H.hc1 H.hhd]

theorem Hull.t145 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (xx, xy) (f, 1) := by
  simp only [sarea]
  linarith [H.hxf, mul_nonneg H.hfb H.hxy1]

theorem Hull.t146 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (xx, xy) (0, h) := by
  simp only [sarea]
  linarith [mul_nonneg H.ha H.hb, mul_nonneg H.ha H.hfb, mul_nonneg H.ha H.hxf, mul_nonneg H.hha
      H.hfb, mul_nonneg H.hha H.hxf, mul_nonneg H.hb H.hda, mul_nonneg H.hb H.hxd]

theorem Hull.t156 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (b, 0) (f, 1) (0, h) := by
  simp only [sarea]
  linarith [H.hb, mul_nonneg H.ha H.hfb, mul_nonneg H.hha H.hfb]

theorem Hull.t234 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (c, 0) (1, d) (xx, xy) := by
  simp only [sarea]
  linarith [mul_nonneg H.ha H.hx1, mul_nonneg H.hc1 H.hxd, mul_nonneg H.hda H.hx1]

theorem Hull.t235 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (c, 0) (1, d) (f, 1) := by
  simp only [sarea]
  linarith [H.hc1, mul_nonneg H.ha H.hcf, mul_nonneg H.hda H.hcf]

theorem Hull.t236 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (c, 0) (1, d) (0, h) := by
  simp only [sarea]
  linarith [H.ha, H.hda, mul_nonneg H.hc1 H.hhd]

theorem Hull.t245 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (c, 0) (xx, xy) (f, 1) := by
  simp only [sarea]
  linarith [H.hDXF, mul_nonneg H.ha H.hxf, mul_nonneg H.hc1 H.hxy1, mul_nonneg H.hda H.hxf]

theorem Hull.t246 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (c, 0) (xx, xy) (0, h) := by
  simp only [sarea]
  rcases le_total xy h with hs | hs
  · replace hs : 0 ≤ h - xy := sub_nonneg.2 hs
    linarith [H.hDXF, mul_nonneg H.ha H.hb, mul_nonneg H.ha H.hfb, mul_nonneg H.ha H.hxf,
        mul_nonneg H.hh1 H.hx1, mul_nonneg H.hb H.hda, mul_nonneg H.hb H.hxd, mul_nonneg H.hc1 hs,
        mul_nonneg H.hda H.hfb, mul_nonneg H.hda H.hxf, mul_nonneg H.hfb H.hxd]
  · replace hs : 0 ≤ xy - h := sub_nonneg.2 hs
    linarith [mul_nonneg H.ha H.hb, mul_nonneg H.ha H.hfb, mul_nonneg H.ha H.hxf, mul_nonneg H.hha
        H.hfb, mul_nonneg H.hha H.hxf, mul_nonneg H.hb H.hda, mul_nonneg H.hb H.hxd, mul_nonneg
        H.hcb hs]

theorem Hull.t256 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (c, 0) (f, 1) (0, h) := by
  simp only [sarea]
  linarith [H.hb, H.hfb, mul_nonneg H.hh1 H.hcf]

theorem Hull.t345 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (1, d) (xx, xy) (f, 1) := by
  simp only [sarea]
  linarith [H.hDXF]

theorem Hull.t346 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (1, d) (xx, xy) (0, h) := by
  simp only [sarea]
  linarith [H.hDXF, mul_nonneg H.hh1 H.hx1, mul_nonneg H.hb H.hxd, mul_nonneg H.hfb H.hxd]

theorem Hull.t356 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (1, d) (f, 1) (0, h) := by
  simp only [sarea]
  linarith [H.hh1, mul_nonneg H.hb H.hhd, mul_nonneg H.hhd H.hfb]

theorem Hull.t456 (H : Hull a h b c d f xx xy) :
    0 ≤ sarea (xx, xy) (f, 1) (0, h) := by
  simp only [sarea]
  linarith [mul_nonneg H.hh1 H.hxf, mul_nonneg H.hb H.hxy1, mul_nonneg H.hfb H.hxy1]

/-- The hull is strictly convex when every hull triangle has doubled area at least `8 / 73`. -/
theorem Hull.convex (H : Hull a h b c d f xx xy)
    (hs : ∀ i j k : Fin 7, i < j → j < k →
      (8 / 73 : ℝ) ≤ |sarea (heptV a h b c d f xx xy i) (heptV a h b c d f xx xy j) (heptV a h b c
          d f xx xy k)|) :
    IsConvexPolygon (heptV a h b c d f xx xy) := by
  intro i j k hij hjk
  refine pos_of_nonneg_of_le_abs (by norm_num) ?_ (hs i j k hij hjk)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.reduceLT, Fin.isValue] at hij ⊢
      <;>
    fin_cases k <;> simp only [Fin.reduceFinMk, Fin.reduceLT, Fin.isValue] at hjk ⊢
  · exact H.t012
  · exact H.t013
  · exact H.t014
  · exact H.t015
  · exact H.t016
  · exact H.t023
  · exact H.t024
  · exact H.t025
  · exact H.t026
  · exact H.t034
  · exact H.t035
  · exact H.t036
  · exact H.t045
  · exact H.t046
  · exact H.t056
  · exact H.t123
  · exact H.t124
  · exact H.t125
  · exact H.t126
  · exact H.t134
  · exact H.t135
  · exact H.t136
  · exact H.t145
  · exact H.t146
  · exact H.t156
  · exact H.t234
  · exact H.t235
  · exact H.t236
  · exact H.t245
  · exact H.t246
  · exact H.t256
  · exact H.t345
  · exact H.t346
  · exact H.t356
  · exact H.t456

end Heilbronn.Nine.SixBoundaryTwoTopTriangular
