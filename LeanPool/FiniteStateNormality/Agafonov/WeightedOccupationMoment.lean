/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedStationary
public import LeanPool.FiniteStateNormality.Agafonov.FinitePoisson
public import LeanPool.FiniteStateNormality.Agafonov.FinitePathVariance
public import LeanPool.FiniteStateNormality.Agafonov.FiniteVariance

/-! Linear second moments for centered state-letter occupation rewards. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators Matrix
open Filter Topology
namespace Selector
variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem transitionMatrix_mulVec (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (g : Q → ℝ) (q : Q) :
    (M.transitionMatrix α *ᵥ g) q = ∑ a, α.prob a * g (M.step q a) := by
  simp only [Matrix.mulVec, dotProduct, transitionMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

/-- Stationary mean of a bounded state/current-letter reward. -/
def stationaryRewardMean (α : LetterDistribution b) (π : Q → ℝ)
    (F : Q → Fin b → ℝ) : ℝ := ∑ q, π q * ∑ a, α.prob a * F q a

/-- Every centered state-letter reward has a uniform linear second-moment bound. -/
theorem exists_pathReward_second_moment_bound (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    (F : Q → Fin b → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n q,
      α.wordExpect n (fun w =>
        (M.pathReward F q w - (n : ℝ) * stationaryRewardMean α π F) ^ 2) ≤ C * (n + 1) := by
  let m := stationaryRewardMean α π F
  let f : Q → ℝ := fun q => (∑ a, α.prob a * F q a) - m
  have hf : ∑ q, π q * f q = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.1.2, one_mul]
    exact sub_self m
  obtain ⟨g, hg⟩ := FiniteMarkov.exists_poisson_solution
    (M.transitionMatrix_mem_rowStochastic α)
    ((M.transitionMatrix_isIrreducible_iff α hα).mpr hM) hπ f hf
  let D : Q → Fin b → ℝ := fun q a => F q a - m - g q + g (M.step q a)
  have hD : ∀ q, ∑ a, α.prob a * D q a = 0 := by
    intro q
    have he := congrFun hg q
    simp only [Pi.sub_apply, f, M.transitionMatrix_mulVec α] at he
    dsimp [D]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, α.sum_eq_one, one_mul]
    linarith
  let B := ∑ q, ∑ a, (D q a) ^ 2
  let G := ∑ q, |g q|
  have hB : 0 ≤ B := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hG : ∀ q, |g q| ≤ G := fun q =>
    Finset.single_le_sum (fun s _ => abs_nonneg (g s)) (Finset.mem_univ q)
  have hDb : ∀ q a, (D q a) ^ 2 ≤ B := by
    intro q a
    calc
      _ ≤ ∑ a, (D q a) ^ 2 := Finset.single_le_sum (fun a _ => sq_nonneg _) (Finset.mem_univ a)
      _ ≤ B := Finset.single_le_sum
        (fun q _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ q)
  refine ⟨2 * B + 8 * G ^ 2, by positivity, ?_⟩
  intro n q
  have hmoment := M.expect_pathReward_sq_le_of_potential α (fun q a => F q a - m) D g
    (by intro q a; dsimp [D]; ring) hD B G hDb hG n q
  have heq : α.wordExpect n (fun w => (M.pathReward F q w - (n : ℝ) * m) ^ 2) =
      α.wordExpect n (fun w => (M.pathReward (fun q a => F q a - m) q w) ^ 2) := by
    apply α.wordExpect_congr
    intro w hw
    simp only [M.pathReward_sub, M.pathReward_const, hw]
  change α.wordExpect n (fun w => (M.pathReward F q w - (n : ℝ) * m) ^ 2) ≤ _
  rw [heq]
  apply hmoment.trans
  nlinarith [sq_nonneg G, (show (0 : ℝ) ≤ n by positivity)]

/-- Mean-square discrepancy of normalized occupation rewards tends to zero. -/
theorem pathReward_meanSquare_tendsto_zero (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    (F : Q → Fin b → ℝ) (q : Q) :
    Tendsto (fun n : ℕ =>
      (∑ w : Fin n → Fin b, α.wordMass (List.ofFn w) *
        (M.pathReward F q (List.ofFn w) - (n : ℝ) * stationaryRewardMean α π F) ^ 2) /
          (n : ℝ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := M.exists_pathReward_second_moment_bound α hα hM hπ F
  have hlim : Tendsto (fun n : ℕ => C / n + (C / n) / n) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat C
    simpa only [zero_add, zero_mul, div_eq_mul_inv, one_mul] using
      h.add (h.mul (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)))
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => ?_)
    (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩) hlim
  · exact div_nonneg (Finset.sum_nonneg fun w _ =>
    mul_nonneg (α.wordMass_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  · have h := hbound n q
    rw [α.wordExpect_eq_sum] at h
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      _ ≤ C * (n + 1) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
      _ = _ := by field_simp

end Selector
end Agafonov
