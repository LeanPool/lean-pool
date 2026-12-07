/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedOccupationMoment

/-! Uniform finite-word typicality, before any normal-input transfer. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators Matrix
open Filter Topology
namespace Selector
variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The expected normalized absolute discrepancy tends to zero. -/
theorem pathReward_absMean_tendsto_zero (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    (F : Q → Fin b → ℝ) (q : Q) :
    Tendsto (fun n : ℕ =>
      (∑ w : Fin n → Fin b, α.wordMass (List.ofFn w) *
        |M.pathReward F q (List.ofFn w) - (n : ℝ) * stationaryRewardMean α π F|) / n)
      atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (M.pathReward_meanSquare_tendsto_zero α hα hM hπ F q)
  simp only [Real.sqrt_zero] at hsqrt
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => ?_)
    (Filter.Eventually.of_forall fun n => ?_) hsqrt
  · exact div_nonneg (Finset.sum_nonneg fun w _ =>
      mul_nonneg (α.wordMass_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
  · have h := finite_weighted_abs_sum_le_sqrt
      (fun w : Fin n → Fin b => α.wordMass (List.ofFn w))
      (fun w => M.pathReward F q (List.ofFn w) - (n : ℝ) * stationaryRewardMean α π F)
      (fun w => α.wordMass_nonneg _) (α.sum_wordMass n)
    calc
      _ ≤ Real.sqrt (∑ w : Fin n → Fin b, α.wordMass (List.ofFn w) *
          (M.pathReward F q (List.ofFn w) - (n : ℝ) * stationaryRewardMean α π F) ^ 2) / n :=
        div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
      _ = _ := by
        dsimp only [Function.comp_def]
        rw [Real.sqrt_div, Real.sqrt_sq (Nat.cast_nonneg n)]
        exact Finset.sum_nonneg fun w _ => mul_nonneg (α.wordMass_nonneg _) (sq_nonneg _)

/-- One finite-word observable bounds discrepancies from every initial state. -/
noncomputable def uniformPathDiscrepancy (M : Selector (Fin b) Q)
    (F : Q → Fin b → ℝ) (m : ℝ) (w : List (Fin b)) : ℝ :=
  ∑ q, |M.pathReward F q w - (w.length : ℝ) * m|

omit [DecidableEq Q] in
theorem uniformPathDiscrepancy_nonneg (M : Selector (Fin b) Q)
    (F : Q → Fin b → ℝ) (m : ℝ) (w : List (Fin b)) :
    0 ≤ M.uniformPathDiscrepancy F m w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq Q] in
theorem abs_pathReward_le_uniformPathDiscrepancy (M : Selector (Fin b) Q)
    (F : Q → Fin b → ℝ) (m : ℝ) (w : List (Fin b)) (q : Q) :
    |M.pathReward F q w - (w.length : ℝ) * m| ≤ M.uniformPathDiscrepancy F m w := by
  unfold uniformPathDiscrepancy
  exact Finset.single_le_sum
    (s := Finset.univ) (f := fun r : Q => |M.pathReward F r w - (w.length : ℝ) * m|)
    (fun r _ => abs_nonneg _) (Finset.mem_univ q)

/-- Uniformity over all starting states costs only a finite sum. -/
theorem uniformPathDiscrepancy_mean_tendsto_zero (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    (F : Q → Fin b → ℝ) :
    Tendsto (fun n : ℕ =>
      (∑ w : Fin n → Fin b, α.wordMass (List.ofFn w) *
        M.uniformPathDiscrepancy F (stationaryRewardMean α π F) (List.ofFn w)) / n)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset Q)
    (fun q _ => M.pathReward_absMean_tendsto_zero α hα hM hπ F q)
  simp only [Finset.sum_const_zero] at h
  convert h using 1
  funext n
  simp only [uniformPathDiscrepancy, List.length_ofFn, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

end Selector
end Agafonov
