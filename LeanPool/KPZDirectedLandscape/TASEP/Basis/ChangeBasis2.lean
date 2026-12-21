/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Basis.ChangeBasis
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! The inverse of the top moment matrix recovers the dual column at every level. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem bfps_dual_expansion_moment {N : ℕ} (t : ℝ≥0) (y : Config N)
    (i n k : Fin N) (hk : k ≤ n) :
    HasSum (fun z : ℤ => (∑ j : Fin N, bfpsMomentLimit t y i j * bfpsDualColumn t y n z j) *
        bfpsWeightedPsi t ((n.val : ℤ) - k.val) (y.val k) z)
      (bfpsMomentLimit t y i k) := by
  have hs := hasSum_sum (s := Finset.univ) (fun (j : Fin N) _ =>
    (hasSum_bfps_dual_column_pairing t y n j k hk).mul_left (bfpsMomentLimit t y i j))
  have hs' := hs.congr_fun
    (g := fun z : ℤ => (∑ j : Fin N, bfpsMomentLimit t y i j * bfpsDualColumn t y n z j) *
      bfpsWeightedPsi t ((n.val : ℤ) - k.val) (y.val k) z)
    (fun z => by simp only [Finset.sum_mul, mul_assoc])
  have he : (∑ j : Fin N, bfpsMomentLimit t y i j * (if k = j then 1 else 0)) =
      bfpsMomentLimit t y i k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), mul_zero]
    · simp
  rwa [he] at hs'

open Classical in
private theorem bfps_virtual_eq_dual_expansion {N : ℕ} (t : ℝ≥0) (y : Config N)
    (i n : Fin N) (z : ℤ) :
    virtualPolynomial i n z = ∑ j : Fin N, bfpsMomentLimit t y i j * bfpsDualColumn t y n z j := by
  let v : Polynomial ℝ := if i ≤ n then virtualRisingPolynomial (n.val - i.val) else 0
  have hv : v.natDegree ≤ n.val := by
    by_cases hi : i ≤ n
    · rw [show v = _ from ite_eq_left hi, virtual_rising_polynomial_natDegree]
      exact Nat.sub_le ..
    · simp only [v, ite_eq_right hi, natDegree_zero, Nat.zero_le]
  have hev (w : ℤ) : v.eval (w : ℝ) = virtualPolynomial i n w := by
    by_cases hi : i ≤ n
    · dsimp only [v]
      rw [ite_eq_left hi, virtual_polynomial_eq_rising_eval i n hi]
    · dsimp only [v]
      rw [ite_eq_right hi, eval_zero, virtual_polynomial_before_birth (lt_of_not_ge hi)]
  choose q hq heq using bfps_dual_column_is_polynomial (t : ℝ) y n
  let r := v - ∑ j : Fin N, C (bfpsMomentLimit t y i j) * q j
  have hr : r.natDegree ≤ n.val := (natDegree_sub_le _ _).trans (max_le hv
    (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hq j)))
  have her (w : ℤ) : r.eval (w : ℝ) = virtualPolynomial i n w -
      ∑ j : Fin N, bfpsMomentLimit t y i j * bfpsDualColumn t y n w j := by
    simp only [r, eval_sub, hev, eval_finsetSum, eval_mul, eval_C, ← heq]
  have hz := bfps_polynomial_eq_zero_of_moments t y n r hr (fun k hk => by
    have hs := (hasSum_virtual_basis_moment t y i n k hk).sub
      (bfps_dual_expansion_moment t y i n k hk)
    rw [sub_self] at hs
    exact hs.congr_fun fun w => by rw [her, sub_mul]) z
  exact sub_eq_zero.mp ((her z).symm.trans hz)

open Classical in
theorem bfps_inverse_moment_mul_virtual {N : ℕ} (t : ℝ≥0) (y : Config N) (n : Fin N) (z : ℤ) :
    (bfpsMomentLimit t y)⁻¹ *ᵥ (fun i => virtualPolynomial i n z) = bfpsDualColumn t y n z := by
  have h : (bfpsMomentLimit t y) *ᵥ bfpsDualColumn t y n z =
      fun i => virtualPolynomial i n z := by
    funext i
    exact (bfps_virtual_eq_dual_expansion t y i n z).symm
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (bfpsMomentLimit_det_ne_zero t y)), Matrix.one_mulVec]

end KPZDirectedLandscape.TASEP
