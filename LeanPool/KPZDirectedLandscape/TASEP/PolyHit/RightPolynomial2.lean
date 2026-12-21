/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import LeanPool.KPZDirectedLandscape.TASEP.PolyHit.RightPolynomial

/-! The strict-hit recursion preserves polynomiality after removing the endpoint factor. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem polyHit_strict_hit_sum_polynomial (lower : ℤ) (bs : List ℤ) (x : ℤ) :
    ∃ p : Polynomial ℝ, ∀ z : ℤ,
      strictHitSum lower (fun m w => qBar m w z) bs x = (2 : ℝ) ^ z * p.eval (z : ℝ) := by
  induction bs generalizing x with
  | nil =>
      exact ⟨0, fun z => by simp only [strictHitSum, Polynomial.eval_zero, mul_zero]⟩
  | cons b bs ih =>
      by_cases h : b < x
      · obtain ⟨p, hp⟩ := polyHit_qBar_polynomial ⟨bs.length + 1, Nat.succ_pos _⟩ x
        refine ⟨p, fun z => ?_⟩
        rw [strictHitSum, ite_eq_left h, hp]
      · choose p hp using ih
        refine ⟨∑ w ∈ Finset.Ioo lower x, Polynomial.C (qPower 1 x w) * p w, fun z => ?_⟩
        rw [strictHitSum, ite_eq_right h]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [hp w z]
        ac_rfl

end KPZDirectedLandscape.TASEP
