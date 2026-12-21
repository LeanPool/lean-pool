/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals2

/-! The conjugated boundary polynomial and the anchored difference at one step. -/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- The row obtained by solving the conjugated backward difference from its terminal constant. -/
noncomputable def boundaryPolynomial (centers : List ℤ) (lastCenter : ℤ) : ℤ → ℝ :=
  centers.foldr anchoredDifferenceInverse (fun _ => (2 : ℝ) ^ (-lastCenter))

theorem boundaryPolynomial_cons_anchor (a : ℤ) (centers : List ℤ) (c : ℤ) :
    boundaryPolynomial (a :: centers) c a = 0 :=
  anchoredDifferenceInverse_apply_anchor a (boundaryPolynomial centers c)

theorem boundaryPolynomial_cons_sub (a : ℤ) (centers : List ℤ) (c z : ℤ) :
    boundaryPolynomial (a :: centers) c (z - 1) - boundaryPolynomial (a :: centers) c z =
      boundaryPolynomial centers c z :=
  anchoredDifferenceInverse_sub a (boundaryPolynomial centers c) z

end KPZDirectedLandscape.TASEP
