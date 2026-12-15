/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedTransition
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStationary

/-! The unique stationary law for a strongly connected weighted automaton. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators Matrix
open Filter Topology
namespace Selector
variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- M0--M1 of the original route, with the stationary law produced by a proof. -/
theorem exists_stationary_cesaro (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (M.transitionMatrix α) π ∧
      (∀ r, 0 < π r) ∧
      (∀ ρ, FiniteMarkov.IsStationary (M.transitionMatrix α) ρ → ρ = π) ∧
      (∀ q r, Tendsto
        (fun n : ℕ => (∑ k ∈ Finset.range n, (M.transitionMatrix α ^ k) q r) / n)
        atTop (𝓝 (π r))) ∧
      (∀ q r, Tendsto
        (fun n : ℕ => (∑ k ∈ Finset.range n, (M.transitionMatrix α ^ (k + 1)) q r) / n)
        atTop (𝓝 (π r))) := by
  let : Nonempty Q := ⟨M.start⟩
  have hs := M.transitionMatrix_mem_rowStochastic α
  have hi := (M.transitionMatrix_isIrreducible_iff α hα).mpr hM
  obtain ⟨π, hπ⟩ := FiniteMarkov.exists_stationary hs
  exact ⟨π, hπ, hπ.pos hi, fun ρ hρ => hρ.unique hi hπ,
    FiniteMarkov.cesaro_zero_tendsto hs hi hπ,
    FiniteMarkov.cesaro_one_tendsto hs hi hπ⟩

/-- Joint pre-read state and current-letter transitions used for the occupation estimates
in Section 4 of Huang and Mayordomo's December 2026 manuscript. -/
noncomputable def stateLetterMatrix (M : Selector (Fin b) Q) (α : LetterDistribution b) :
    Matrix (Q × Fin b) (Q × Fin b) ℝ :=
  fun qa rc => if M.step qa.1 qa.2 = rc.1 then α.prob rc.2 else 0

theorem stateLetterMatrix_mem_rowStochastic (M : Selector (Fin b) Q)
    (α : LetterDistribution b) :
    M.stateLetterMatrix α ∈ Matrix.rowStochastic ℝ (Q × Fin b) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro qa rc
    dsimp [stateLetterMatrix]
    split <;> simp_all [α.nonneg]
  · intro qa
    simp only [stateLetterMatrix, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa using α.sum_eq_one

/-- A positive number of joint-chain steps factors into a state power and the final letter. -/
theorem stateLetterMatrix_pow_succ (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (n : ℕ) (qa rc : Q × Fin b) :
    (M.stateLetterMatrix α ^ (n + 1)) qa rc =
      (M.transitionMatrix α ^ n) (M.step qa.1 qa.2) rc.1 * α.prob rc.2 := by
  induction n generalizing qa rc with
  | zero =>
    simp [stateLetterMatrix, Matrix.one_apply, ite_mul]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [ih]
    simp only [stateLetterMatrix, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← mul_assoc]
    rw [← Finset.sum_mul, pow_succ', M.transitionMatrix_mul]

omit [Fintype Q] in
/-- Full support and strong connectivity also make the joint chain irreducible. -/
theorem stateLetterMatrix_isIrreducible [Finite Q] (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r) :
    (M.stateLetterMatrix α).IsIrreducible := by
  let := Fintype.ofFinite Q
  have hstate := (M.transitionMatrix_isIrreducible_iff α hα).mpr hM
  apply (Matrix.isIrreducible_iff_exists_pow_pos
    (fun i j => Matrix.nonneg_of_mem_rowStochastic
      (M.stateLetterMatrix_mem_rowStochastic α) (i := i) (j := j))).mpr
  intro qa rc
  obtain ⟨n, _, hn⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hstate.nonneg).mp hstate
      (M.step qa.1 qa.2) rc.1
  exact ⟨n + 1, by omega, by rw [M.stateLetterMatrix_pow_succ]; exact mul_pos hn (hα rc.2)⟩

/-- The joint stationary distribution is exactly `π(q) α(a)`. -/
theorem stateLetterMatrix_stationary (M : Selector (Fin b) Q) (α : LetterDistribution b)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π) :
    FiniteMarkov.IsStationary (M.stateLetterMatrix α)
      (fun qa => π qa.1 * α.prob qa.2) := by
  refine ⟨⟨fun qa => mul_nonneg (hπ.1.1 qa.1) (α.nonneg qa.2), ?_⟩, ?_⟩
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum, α.sum_eq_one, mul_one, hπ.1.2]
  · funext rc
    have h := congrFun hπ.2 rc.1
    simp only [Matrix.vecMul, dotProduct, transitionMatrix, Finset.mul_sum] at h
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, stateLetterMatrix]
    calc
      _ = (∑ q, ∑ a, π q * (if M.step q a = rc.1 then α.prob a else 0)) *
          α.prob rc.2 := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp_all [mul_assoc]
      _ = _ := by rw [h]

/-- The original joint-chain Cesàro limit, with its product stationary law. -/
theorem stateLetterMatrix_cesaro_tendsto (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    (qa rc : Q × Fin b) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      (M.stateLetterMatrix α ^ (k + 1)) qa rc) / n)
      atTop (𝓝 (π rc.1 * α.prob rc.2)) :=
  FiniteMarkov.cesaro_one_tendsto (M.stateLetterMatrix_mem_rowStochastic α)
    (M.stateLetterMatrix_isIrreducible α hα hM) (M.stateLetterMatrix_stationary α hπ) qa rc

end Selector
end Agafonov
