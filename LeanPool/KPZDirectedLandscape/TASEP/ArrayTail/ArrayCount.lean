/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints2
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.BigOperators

/-! The polynomial number of integer triangles in a finite rectangle. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Each slot in the rectangle independently has `m + 1` possible values. -/
theorem card_rectangleArrays_add_nat (N : ℕ) (L : ℤ) (m : ℕ) :
    (rectangleArrays N L (L + m)).card = (m + 1) ^ (∑ n : Fin N, (n.val + 1)) := by
  have hwidth : (L + (m : ℤ) + 1 - L).toNat = m + 1 := by omega
  simp only [rectangleArrays, Fintype.card_piFinset, Int.card_Icc, hwidth,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

end KPZDirectedLandscape.TASEP
