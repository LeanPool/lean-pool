/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.Absolute
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.ArrayCount2
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.LowerSupport
import Mathlib.Probability.ConditionalProbability

/-! Absolute mass of the full interlacing BFPS array weight. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem abs_arrayTerminalWeight_le_permutation_sum {N : ℕ}
    (g : ℤ → Fin N → ℝ) (A : ParticleArray N) :
    |arrayTerminalWeight g A| ≤ ∑ σ : Equiv.Perm (Fin N), ∏ j, |g (arrayTop A j) (σ.symm j)| := by
  rw [arrayTerminalWeight, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  rw [abs_mul, hsign, one_mul, Finset.abs_prod]
  exact le_of_eq (Fintype.prod_equiv σ _ _ fun i => by simp)

open Classical in
theorem summable_abs_bfps_interlacing {N : ℕ} (t : ℝ≥0) (y : Config N) :
    Summable (fun A : ParticleArray N => if arrayInterlaces A then
      |arrayTerminalWeight (bfpsTerminal t y) A| else 0) := by
  obtain ⟨L, hL⟩ := exists_bfps_common_floor y
  let f (σ : Equiv.Perm (Fin N)) (m : Fin N → ℕ) :=
    ∏ j, |bfpsTerminal t y (L + m j) (σ.symm j)|
  let g (σ : Equiv.Perm (Fin N)) (A : ParticleArray N) :=
    if arrayInterlaces A ∧ (∀ j, L ≤ arrayTop A j) then f σ (arrayTailTopOffsets L A) else 0
  have hs (σ : Equiv.Perm (Fin N)) : Summable (g σ) :=
    summable_arrayTail_of_top_offsets L (f σ) (fun _ => by dsimp [f]; positivity)
      (summable_bfps_terminal_product_weighted t y L _ σ.symm)
  have hsum : Summable (fun A => ∑ σ, g σ A) := summable_sum (fun σ _ => hs σ)
  have hg (A : ParticleArray N) : 0 ≤ ∑ σ, g σ A :=
    Finset.sum_nonneg fun σ _ => by dsimp [g, f]; split <;> positivity
  refine hsum.of_nonneg_of_le (fun A => by split <;> positivity) fun A => ?_
  by_cases hA : arrayInterlaces A
  · rw [ite_eq_left hA]
    by_cases htop : ∀ j, L ≤ arrayTop A j
    · refine (abs_arrayTerminalWeight_le_permutation_sum (bfpsTerminal t y) A).trans ?_
      apply Finset.sum_le_sum
      intro σ _
      dsimp only [g]
      rw [ite_eq_left ⟨hA, htop⟩]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro j _
      rw [arrayTail_top_eq_floor_add_offset L A j (htop j)]
    · push Not at htop
      obtain ⟨j, hj⟩ := htop
      rw [arrayTerminalWeight_bfps_eq_zero_below_floor t y hL A j hj, abs_zero]
      exact hg A
  · rw [ite_eq_right hA]
    exact hg A

end KPZDirectedLandscape.TASEP
