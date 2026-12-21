/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import LeanPool.KPZDirectedLandscape.TASEP.Virtual.Recurrence2
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.FactorialBound2
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Degree2
import LeanPool.KPZDirectedLandscape.TASEP.TransferTail.Propagation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Probability.ConditionalProbability

/-! The factorial tail of a terminal mode remains summable against a virtual row. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem summable_bfps_moment_offsets {N : ℕ} (t : ℝ≥0) (y : Config N)
    (L : ℤ) (i n : Fin N) (hin : i ≤ n) (j : Fin N) :
    Summable (fun m : ℕ => virtualPolynomial i n (L + m) * bfpsTerminal t y (L + m) j) := by
  obtain ⟨p, _, _, hp⟩ := virtualPolynomial_eq_eval_of_le i n hin
  obtain ⟨C, hC, hpol⟩ := polynomial_eval_add_nat_bound p (L : ℝ)
  obtain ⟨B, hB, hs, hb⟩ :=
    schutzF_tail_majorant ((j.val : ℤ) - (N - 1 : ℕ)) (L - y.val j) t
  refine ((hs p.natDegree).mul_left C).of_norm_bounded fun m => ?_
  have harg : L + (m : ℤ) - y.val j = L - y.val j + (m : ℤ) := by omega
  rw [Real.norm_eq_abs, abs_mul, hp, Int.cast_add, Int.cast_natCast, bfpsTerminal,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, harg, ← mul_assoc]
  exact mul_le_mul (hpol m) (hb t le_rfl m) (abs_nonneg _)
    (mul_nonneg hC (pow_nonneg (by positivity) _))

open Classical in
/-- The absolutely convergent virtual-row pairing has the same sum over all integers
as it does above the common floor. -/
theorem hasSum_bfps_moment_entry {N : ℕ} (t : ℝ≥0) (y : Config N)
    (L : ℤ) (i n : Fin N) (hin : i ≤ n) (j : Fin N)
    (hL : L ≤ y.val j - (N : ℤ)) :
    HasSum (fun z : ℤ => virtualPolynomial i n z * bfpsTerminal t y z j)
      (∑' z : ℤ, virtualPolynomial i n z * bfpsTerminal t y z j) := by
  let f (z : ℤ) := virtualPolynomial i n z * bfpsTerminal t y z j
  let g (m : ℕ) : ℤ := L + (m : ℤ)
  have hg : Function.Injective g := fun a b hab => by dsimp [g] at hab; omega
  have hz (z : ℤ) (hz : z ∉ Set.range g) : f z = 0 := by
    have hlt : z < L := by
      by_contra hn
      exact hz ⟨(z - L).toNat, by dsimp [g]; omega⟩
    dsimp only [f]
    rw [bfpsTerminal_vanishes_below_rectangle t y j hL hlt, mul_zero]
  have hs : Summable (f ∘ g) := summable_bfps_moment_offsets t y L i n hin j
  exact ((hg.hasSum_iff hz).mp hs.hasSum).summable.hasSum

end KPZDirectedLandscape.TASEP
