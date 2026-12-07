/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality
public import LeanPool.FiniteStateNormality.Agafonov.RecurrentComponent
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# The finite Markov matrix induced by Bernoulli letters

This is the weighted adapter for the matrix preceding Schnorr--Stimm (4.3)
and Section 3.2 of the Huang--Lutz--Mayordomo--Stull exposition.
Stochasticity permits zero weights; the reachability equivalence requires
full support. No aperiodicity is assumed.
-/

@[expose] public section


namespace Agafonov
open scoped BigOperators
namespace LetterDistribution
variable {b : ℕ}

/-- Full support is a separate hypothesis, not part of a probability vector. -/
def FullSupport (α : LetterDistribution b) : Prop := ∀ a, 0 < α.prob a

theorem wordMass_pos (α : LetterDistribution b) (hα : α.FullSupport)
    (w : List (Fin b)) : 0 < α.wordMass w := by
  induction w with
  | nil => simp
  | cons a w ih => exact mul_pos (hα a) ih

theorem exists_pos (α : LetterDistribution b) : ∃ a, 0 < α.prob a := by
  have h : 0 < ∑ a, α.prob a := by rw [α.sum_eq_one]; norm_num
  simpa using (Finset.sum_pos_iff_of_nonneg (fun a _ => α.nonneg a)).mp h

end LetterDistribution

namespace Selector
variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- One-step state transition probabilities under independent `α` letters. -/
noncomputable def transitionMatrix (M : Selector (Fin b) Q) (α : LetterDistribution b) :
    Matrix Q Q ℝ := fun q r => ∑ a, if M.step q a = r then α.prob a else 0

omit [Fintype Q] in
theorem transitionMatrix_nonneg (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (q r : Q) : 0 ≤ M.transitionMatrix α q r := by
  exact Finset.sum_nonneg fun a _ => by split <;> simp_all [α.nonneg]

theorem transitionMatrix_sum (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (q : Q) : ∑ r, M.transitionMatrix α q r = 1 := by
  simp only [transitionMatrix]
  rw [Finset.sum_comm]
  simpa using α.sum_eq_one

theorem transitionMatrix_mem_rowStochastic (M : Selector (Fin b) Q)
    (α : LetterDistribution b) : M.transitionMatrix α ∈ Matrix.rowStochastic ℝ Q :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨M.transitionMatrix_nonneg α, M.transitionMatrix_sum α⟩

omit [Fintype Q] in
theorem transitionMatrix_pos_iff (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (q r : Q) :
    0 < M.transitionMatrix α q r ↔ ∃ a, M.step q a = r ∧ 0 < α.prob a := by
  rw [transitionMatrix, Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    apply exists_congr
    intro a
    split <;> simp_all
  · intro a _
    split <;> simp_all [α.nonneg]

/-- Matrix multiplication on the left is the expectation of the next state. -/
theorem transitionMatrix_mul (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (A : Matrix Q Q ℝ) (q r : Q) :
    (M.transitionMatrix α * A) q r = ∑ a, α.prob a * A (M.step q a) r := by
  simp only [Matrix.mul_apply, transitionMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

/-- Finite words realize the powers of the induced Markov matrix exactly. -/
theorem transitionMatrix_pow (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (n : ℕ) (q r : Q) :
    (M.transitionMatrix α ^ n) q r =
      ∑ w : Fin n → Fin b,
        if M.run q (List.ofFn w) = r then α.wordMass (List.ofFn w) else 0 := by
  induction n generalizing q with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', M.transitionMatrix_mul]
    simp_rw [ih]
    rw [show (∑ w : Fin (n + 1) → Fin b,
        if M.run q (List.ofFn w) = r then α.wordMass (List.ofFn w) else 0) =
        ∑ aw : Fin b × (Fin n → Fin b),
          if M.run q (List.ofFn (Fin.cons aw.1 aw.2)) = r then
            α.wordMass (List.ofFn (Fin.cons aw.1 aw.2)) else 0 from
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin b)).symm _ _
        (by intro w; simp)]
    rw [Fintype.sum_prod_type]
    simp [List.ofFn_succ, run, Finset.mul_sum, mul_ite]

/-- Positive power entries are precisely positive-mass words of that length. -/
theorem transitionMatrix_pow_pos_iff (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (n : ℕ) (q r : Q) :
    0 < (M.transitionMatrix α ^ n) q r ↔
      ∃ w : Fin n → Fin b, M.run q (List.ofFn w) = r ∧ 0 < α.wordMass (List.ofFn w) := by
  rw [M.transitionMatrix_pow, Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    apply exists_congr
    intro w
    split <;> simp_all
  · intro w _
    split
    · exact α.wordMass_nonneg _
    · exact le_rfl

/-- Every automaton path has positive probability when the alphabet has full support. -/
theorem transitionMatrix_pow_pos_run (M : Selector (Fin b) Q) (α : LetterDistribution b)
    (hα : α.FullSupport) (q : Q) (w : List (Fin b)) :
    0 < (M.transitionMatrix α ^ w.length) q (M.run q w) := by
  apply (M.transitionMatrix_pow_pos_iff α _ _ _).mpr
  exact ⟨w.get, by simp, by simpa using α.wordMass_pos hα w⟩

omit [Fintype Q] in
/-- Strong connectivity is exactly irreducibility under full support.
The extra first letter ensures a positive-length return even for a singleton state space. -/
theorem transitionMatrix_isIrreducible_iff [Finite Q] (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) :
    (M.transitionMatrix α).IsIrreducible ↔ ∀ q r, M.Reaches q r := by
  let := Fintype.ofFinite Q
  rw [Matrix.isIrreducible_iff_exists_pow_pos (M.transitionMatrix_nonneg α)]
  constructor
  · intro h q r
    obtain ⟨n, _, hn⟩ := h q r
    obtain ⟨w, hw, _⟩ := (M.transitionMatrix_pow_pos_iff α n q r).mp hn
    exact ⟨List.ofFn w, hw⟩
  · intro h q r
    obtain ⟨a, _⟩ := α.exists_pos
    obtain ⟨w, hw⟩ := h (M.step q a) r
    refine ⟨(a :: w).length, by simp, ?_⟩
    have hp := M.transitionMatrix_pow_pos_run α hα q (a :: w)
    simpa [run, hw] using hp

end Selector
end Agafonov
