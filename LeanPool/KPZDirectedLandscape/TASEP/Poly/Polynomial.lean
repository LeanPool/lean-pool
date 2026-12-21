/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Newton.NewtonBasis
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Intervals2
import LeanPool.KPZDirectedLandscape.TASEP.Poly.Uniqueness
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Ring

/-! A polynomial antidifference from Newton interpolation and integer Pascal. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private noncomputable def primitiveCoeff (p : Polynomial ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * p.eval (↑(1 + (i : ℤ)) : ℝ)

open Classical in
private noncomputable def newtonPrimitive (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C (-primitiveCoeff p j) * polyChoosePolynomial (j + 1)

open Classical in
private theorem newtonPrimitive_natDegree_le (p : Polynomial ℝ) :
    (newtonPrimitive p).natDegree ≤ p.natDegree + 1 := by
  unfold newtonPrimitive
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans ((polyChoosePolynomial_natDegree_le _).trans ?_)
  exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)

open Classical in
private theorem newtonPrimitive_sub (p : Polynomial ℝ) (z : ℤ) :
    (newtonPrimitive p).eval ((z - 1 : ℤ) : ℝ) -
      (newtonPrimitive p).eval (z : ℝ) = p.eval (z : ℝ) := by
  -- The backward difference in Pascal's identity leaves the offset `z - 1`.
  have hp := eval_eq_sum_polyChoose p p.natDegree le_rfl 1 (z - 1)
  rw [← Int.cast_add, show 1 + (z - 1) = z by omega] at hp
  change p.eval (z : ℝ) =
    ∑ j ∈ Finset.range (p.natDegree + 1), polyChoose (z - 1) j * primitiveCoeff p j at hp
  rw [hp]
  simp only [newtonPrimitive, eval_finsetSum, eval_mul, eval_C,
    eval_polyChoosePolynomial_intCast, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpascal := polyChoose_pascal (z - 1) j
  rw [sub_add_cancel] at hpascal
  rw [hpascal]
  ring

open Classical in
theorem anchoredDifferenceInverse_polynomial (a : ℤ) (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ p.natDegree + 1 ∧
      ∀ z : ℤ, anchoredDifferenceInverse a (fun w : ℤ => p.eval (w : ℝ)) z = q.eval (z : ℝ) := by
  let r := newtonPrimitive p
  let q := r + C (-(r.eval (a : ℝ)))
  refine ⟨q, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le (newtonPrimitive_natDegree_le p)
    rw [natDegree_C]
    exact Nat.zero_le _
  · have hq (z : ℤ) : q.eval (z : ℝ) = r.eval (z : ℝ) + -(r.eval (a : ℝ)) := by
      change (r + C (-(r.eval (a : ℝ)))).eval (z : ℝ) = _
      rw [eval_add, eval_C]
    have hanchor : q.eval (a : ℝ) = 0 := by
      rw [hq, add_neg_cancel]
    have heq : anchoredDifferenceInverse a (fun w : ℤ => p.eval (w : ℝ)) =
        fun z : ℤ => q.eval (z : ℝ) := by
      apply anchoredDifference_ext ((anchoredDifferenceInverse_apply_anchor a _).trans hanchor.symm)
      intro z
      rw [anchoredDifferenceInverse_sub, hq, hq, add_sub_add_right_eq_sub, newtonPrimitive_sub p z]
    exact congrFun heq

end KPZDirectedLandscape.TASEP
