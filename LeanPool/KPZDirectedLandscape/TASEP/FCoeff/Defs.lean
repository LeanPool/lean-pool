/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients2
public import Mathlib.Basic.NNReal.Basic

/-! Schütz coefficients for integer modes and nonnegative time. -/

@[expose] public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

/-- Schütz F. For a positive mode, subtract the terms below the cutoff from the full
polynomial Poisson moment. For a nonpositive mode, take a finite difference. -/
noncomputable def schutzF (n : ℤ) (t : ℝ≥0) (d : ℤ) : ℝ :=
  if 0 < n then
    let p : ℤ → ℝ := fun m => polyChoose (m - d + n - 1) (n.toNat - 1)
    newtonPoisson (n.toNat - 1) t p 0 -
      ∑ m ∈ Finset.range d.toNat, poissonCoeff t m * p m
  else
    let k := (-n).toNat
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * poissonCoeff t (d + j)

end KPZDirectedLandscape.TASEP
