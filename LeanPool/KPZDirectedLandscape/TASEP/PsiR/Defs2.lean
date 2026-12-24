/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients

/-! The small-circle terminal mode as a finite coefficient of the binomial-exponential product. -/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- MQR (2.7), including negative modes defined by a contour about zero alone. -/
noncomputable def psiMode (t : ℝ) (k y x : ℤ) : ℝ :=
  (2 : ℝ) ^ (y - x) *
    ∑ j ∈ Finset.range ((x + k - y).toNat + 1),
      (-1 : ℝ) ^ j * polyChoose k j * poissonCoeff t (x + k - y - j)

end KPZDirectedLandscape.TASEP
