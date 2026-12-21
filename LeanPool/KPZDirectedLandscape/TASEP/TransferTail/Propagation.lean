/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Transfers
public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs2
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Coefficients2
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Transfer
import Mathlib.Probability.ConditionalProbability

/-! Terminal support and conjugated propagation across a single rectangle layer. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem bfpsTerminal_eq_weighted_psiMode {N : ℕ} (t : ℝ≥0) (y : Config N)
    (z : ℤ) (j : Fin N) :
    bfpsTerminal t y z j =
      (2 : ℝ) ^ (z - y.val j) * psiMode t ((N - 1 : ℕ) - (j.val : ℤ)) (y.val j) z := by
  have hj := j.isLt
  have hcast : ((N - 1 - j.val : ℕ) : ℤ) = (N - 1 : ℕ) - (j.val : ℤ) := by omega
  rw [← hcast, psiMode_nat_eq_schutzF, bfpsTerminal]
  congr 2
  omega

open Classical in
theorem bfpsTerminal_vanishes_below_rectangle {N : ℕ} (t : ℝ≥0) (y : Config N)
    {L z : ℤ} (j : Fin N) (hL : L ≤ y.val j - (N : ℤ)) (hz : z < L) :
    bfpsTerminal t y z j = 0 := by
  have hj := j.isLt
  rw [bfpsTerminal_eq_weighted_psiMode, psiMode_eq_zero_of_lt _ _ _ _ (by omega), mul_zero]

open Classical in
/-- After conjugation, the strict descent on the rectangle gives the same one-step
action as the geometric walk on the integers. -/
theorem sum_rectangle_weighted_psiMode {L U : ℤ} (x : ↥(Finset.Icc L U))
    (t : ℝ) (k y : ℤ) (hL : L ≤ y - (k + 1)) :
    (∑ z : ↥(Finset.Icc L U), if z.val < x.val then
      (2 : ℝ) ^ (z.val - y) * psiMode t (k + 1) y z.val else 0) =
      (2 : ℝ) ^ (x.val - y) * psiMode t k y x.val := by
  let f (z : ℤ) := qPower 1 x.val z * psiMode t (k + 1) y z
  have hs : HasSum f (∑ z ∈ Finset.Icc L U, f z) := by
    refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
    have hx := (Finset.mem_Icc.mp x.property).2
    rw [Finset.mem_Icc] at hz
    rcases not_and_or.mp hz with hlo | hhi
    · change qPower 1 x.val z * psiMode t (k + 1) y z = 0
      rw [psiMode_eq_zero_of_lt t (k + 1) y z (by omega), mul_zero]
    · change qPower 1 x.val z * psiMode t (k + 1) y z = 0
      rw [qPower_one, ite_eq_right (by omega), zero_mul]
  have he := hs.unique (hasSum_qPower_one_mul_psiMode t k y x.val)
  rw [← he, Finset.mul_sum, Finset.sum_subtype (Finset.Icc L U) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.val < x.val
  · rw [ite_eq_left hz]
    dsimp only [f]
    rw [qPower_one, ite_eq_left hz, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [show x.val - y + (z.val - x.val) = z.val - y by omega]
  · simp only [f, qPower_one, ite_eq_right hz, zero_mul, mul_zero]

end KPZDirectedLandscape.TASEP
