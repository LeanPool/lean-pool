/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Patterns -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels
variable {ι : Type} {P U H N : ℝ}

/-- Local cost of a prime, with no saving at exceptional primes. -/
def exceptionalCost (R : Finset ℕ) (p : ℕ) : ℝ := if p ∈ R then 1 else (p : ℝ)⁻¹

/-- Product of the local costs over the prime set. -/
def cost (R S : Finset ℕ) : ℝ := ∏ p ∈ S, exceptionalCost R p

lemma cost_nonneg (R S : Finset ℕ) : 0 ≤ cost R S := by
  apply prod_nonneg
  intro p _
  unfold exceptionalCost
  split <;> positivity

lemma sum_indicator_le (A S : Finset ℕ) :
    (∑ p ∈ A, if p ∈ S then (1 : ℝ) else 0) ≤ S.card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card (show A.filter (· ∈ S) ⊆ S from fun p hp => (mem_filter.mp hp).2)

lemma cost_insert_le (R S : Finset ℕ) (p : ℕ) :
    cost R (insert p S) ≤ (1 / (p : ℝ) + (if p ∈ S then 1 else 0) +
      (if p ∈ R then 1 else 0)) * cost R S := by
  have h0 := cost_nonneg R S
  by_cases h : p ∈ S
  · rw [insert_eq_of_mem h, ite_eq_left h]
    apply le_mul_of_one_le_left h0
    split <;> linarith only [one_div_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · unfold cost
    rw [prod_insert h, ite_eq_right h, add_zero]
    apply mul_le_mul_of_nonneg_right _ h0
    unfold exceptionalCost
    split <;> simp [one_div, inv_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

lemma cost_step (R S A : Finset ℕ) :
    (∑ p : ↥A, cost R (insert (p : ℕ) S)) ≤
      (Band.mass A + S.card + R.card) * cost R S := by
  calc
    _ = ∑ p ∈ A, cost R (insert p S) := by rw [← sum_attach A, attach_eq_univ]
    _ ≤ _ := by
      apply (sum_le_sum (fun p _ => cost_insert_le R S p)).trans
      rw [← sum_mul, sum_add_distrib, sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl
        (sum_indicator_le A S)) (sum_indicator_le A R)) (cost_nonneg R S)

private lemma fin_cost (R : Finset ℕ) (hU : 0 ≤ U) (k : ℕ) (A : Fin k → Finset ℕ)
    (hA : ∀ i, Band.mass (A i) ≤ U) :
    (∑ v : Tuple A, cost R (primes v)) ≤ (U + k + R.card) ^ k := by
  induction k with
  | zero => simp [primes, cost]
  | succ k ih =>
    let B (i : Fin k) := A i.succ
    have he (p : ↥(A 0)) (v : Tuple B) :
        primes (Fin.consEquiv (fun i => ↥(A i)) (p, v)) = insert (p : ℕ) (primes v) := by
      ext q
      simp only [primes, mem_image, mem_univ, true_and, mem_insert, Fin.consEquiv_apply]
      rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, eq_comm]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun i => ↥(A i))), Fintype.sum_prod_type,
      sum_comm]
    simp only [he]
    let C : ℝ := U + (↑(k + 1 : ℕ) : ℝ) + R.card
    have hC : 0 ≤ C := by unfold C; positivity
    calc
      _ ≤ ∑ v : Tuple B, C * cost R (primes v) := by
        apply sum_le_sum
        intro v _
        apply (cost_step R (primes v) (A 0)).trans
        apply mul_le_mul_of_nonneg_right _ (cost_nonneg _ _)
        have hs : #(primes v) ≤ k := by
          simpa [primes] using (card_image_le (s:=univ) (f:=fun i => (v i : ℕ)))
        exact add_le_add (add_le_add (hA 0) (by exact_mod_cast Nat.le_succ_of_le hs)) le_rfl
      _ ≤ _ := by
        rw [← mul_sum, pow_succ']
        apply mul_le_mul_of_nonneg_left _ hC
        exact (ih B (fun i => hA _)).trans (pow_le_pow_left₀ (by positivity)
          (by push_cast; linarith) _)

lemma sum_cost [Fintype ι] [DecidableEq ι] (R : Finset ℕ) (A : ι → Finset ℕ)
    (hU : 0 ≤ U) (hA : ∀ i, Band.mass (A i) ≤ U) :
    (∑ v : Tuple A, cost R (primes v)) ≤ (U + Fintype.card ι + R.card) ^ Fintype.card ι := by
  let e := Fintype.equivFin ι
  let B (i : Fin (Fintype.card ι)) := A (e.symm i)
  let t : Tuple A ≃ Tuple B := Equiv.piCongrLeft' (fun i => ↥(A i)) e
  apply le_trans _ (fin_cost R hU _ B (fun i => hA _))
  apply le_of_eq
  apply Fintype.sum_equiv t
  intro v
  apply congrArg (cost R)
  ext p
  simp only [primes, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, (congrArg (fun j => (v j : ℕ)) (e.symm_apply_apply i)).trans hi⟩,
    fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩

end Chowla.MarkedArithmetic
