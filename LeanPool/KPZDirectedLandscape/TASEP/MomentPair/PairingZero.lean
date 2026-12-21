/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Degree
public import Mathlib.Logic.Function.Iterate

/-! The conjugated backward difference removes one boundary anchor at a time. -/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- The adjoint inverse geometric difference after removing the weight `2^z`. -/
def phiBackwardDifference (f : ℤ → ℝ) (z : ℤ) : ℝ := f (z - 1) - f z

theorem phi_backwardDifference_iterate_boundary (centers : List ℤ) (c : ℤ) (m : ℕ)
    (hm : m ≤ centers.length) :
    phiBackwardDifference^[m] (boundaryPolynomial centers c) =
      boundaryPolynomial (centers.drop m) c := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih (by omega), List.drop_eq_getElem_cons (by omega)]
      exact funext (boundaryPolynomial_cons_sub _ _ c)

theorem phi_backwardDifference_iterate_boundary_eq_zero (centers : List ℤ) (c : ℤ) (m : ℕ)
    (hm : centers.length < m) :
    phiBackwardDifference^[m] (boundaryPolynomial centers c) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with heq | hlt
      · rw [← heq, phi_backwardDifference_iterate_boundary _ _ _ le_rfl,
          List.drop_eq_nil_of_le le_rfl]
        funext z
        change (2 : ℝ) ^ (-c) - (2 : ℝ) ^ (-c) = 0
        exact sub_self _
      · rw [ih hlt]
        funext z
        exact sub_self (0 : ℝ)

end KPZDirectedLandscape.TASEP
