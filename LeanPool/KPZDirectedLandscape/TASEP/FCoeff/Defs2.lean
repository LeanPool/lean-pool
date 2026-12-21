/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs

/-! The two defining branches of the Schütz coefficient. -/

public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

theorem schutzF_pos_def {n : ℤ} (hn : 0 < n) (t : ℝ≥0) (d : ℤ) :
    schutzF n t d =
      let p : ℤ → ℝ := fun m => polyChoose (m - d + n - 1) (n.toNat - 1)
      newtonPoisson (n.toNat - 1) t p 0 -
        ∑ m ∈ Finset.range d.toNat, poissonCoeff t m * p m := by
  rw [schutzF, ite_eq_left hn]

theorem schutzF_nonpos_def {n : ℤ} (hn : n ≤ 0) (t : ℝ≥0) (d : ℤ) :
    schutzF n t d =
      let k := (-n).toNat
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * poissonCoeff t (d + j) := by
  rw [schutzF, ite_eq_right (not_lt_of_ge hn)]

end KPZDirectedLandscape.TASEP
