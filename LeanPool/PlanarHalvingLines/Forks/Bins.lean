/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Tree

/-! # Summing mass drops over bins -/

@[expose] public section

namespace Halving.Forks

open Finset Real

theorem sum_le_bins {α : Type*} (S : Finset α) (u : α → ℝ) (g : α → ℝ) (W B : ℕ → ℝ)
    (lo hi : ℕ) (hrange : ∀ E ∈ S, lo ≤ ⌊u E⌋₊ ∧ ⌊u E⌋₊ < hi)
    (hg : ∀ E ∈ S, g E ≤ W ⌊u E⌋₊) (hW : ∀ j, 0 ≤ W j)
    (hB : ∀ j ∈ Finset.Ico lo hi, ((S.filter (fun E => ⌊u E⌋₊ = j)).card : ℝ) ≤ B j) :
    ∑ E ∈ S, g E ≤ ∑ j ∈ Finset.Ico lo hi, B j * W j := by
  classical
  calc ∑ E ∈ S, g E ≤ ∑ E ∈ S, W ⌊u E⌋₊ := Finset.sum_le_sum hg
    _ = ∑ j ∈ Finset.Ico lo hi, ∑ E ∈ S.filter (fun E => ⌊u E⌋₊ = j), W ⌊u E⌋₊ := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro E hE
        rw [Finset.mem_Ico]
        exact hrange E hE
    _ = ∑ j ∈ Finset.Ico lo hi, ((S.filter (fun E => ⌊u E⌋₊ = j)).card : ℝ) * W j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_congr rfl (fun E hE => by rw [(Finset.mem_filter.mp hE).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Ico lo hi, B j * W j := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hB j hj) (hW j)

/-- The vdrop given by `Real.log (s V / s E)`. -/
noncomputable def vdrop {ι : Type*} (s : Finset ι → ℝ) (V E : Finset ι) : ℝ := Real.log (s V / s E)

end Halving.Forks
