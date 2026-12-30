/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Branching

/-!
# Removing one fresh letter from a marked permutation

We keep the permutation itself as the index. In the correction sum every other
active letter contributes exactly one term. A letter on the marked cycle splits
it and a letter on a different cycle joins the two cycles.
-/

public section

namespace Lieb.Tableau

open Equiv Finset MonoidAlgebra Polynomial

variable {n : ℕ}

theorem relabel_poly (τ : Perm (Fin n)) (a : MonoidAlgebra ℂ (Perm (Fin n))) (Q : ℂ[X]) :
    relabel τ (aeval a Q) = aeval (relabel τ a) Q := by
  induction Q using Polynomial.induction_on with
  | C c => rw [aeval_C, aeval_C, AlgEquiv.commutes]
  | add b c hb hc => rw [map_add, map_add, hb, hc, map_add]
  | monomial m c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, ih, aeval_X, map_mul _ _ X, aeval_X]

theorem trSpecht_relabel (p : Nat.Partition n) (τ : Perm (Fin n))
    (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    trSpecht p (relabel τ a) = trSpecht p a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, trSpecht_add, ha, hb, trSpecht_add]
  | single σ z =>
    rw [relabel, domCongr_single, MulAut.conj_apply, trSpecht_single, spechtChar_conj,
      trSpecht_single]

theorem relabel_markedStar (τ : Perm (Fin n)) (z : ℂ) (i : Fin n) :
    relabel τ (markedStar z i) = markedStar z (τ i) := by
  rw [markedStar, map_smul, relabel_starSum, markedStar, Finset.map_erase]
  simp

theorem markedTrace_relabel (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (Q : ℂ[X]) (σ τ : Perm (Fin n)) :
    markedTrace p z (τ i) Q (τ * σ * τ⁻¹) = markedTrace p z i Q σ := by
  rw [markedTrace, markedTrace, ← trSpecht_relabel p τ (_ * single σ 1), map_mul, relabel_poly,
    relabel_markedStar, relabel, domCongr_single, MulAut.conj_apply]

@[simp] theorem markedTrace_one (p : Nat.Partition n) (z : ℂ) (i : Fin n) (σ : Perm (Fin n)) :
    markedTrace p z i 1 σ = spechtChar p σ / spechtChar p 1 := by
  rw [markedTrace, map_one, one_mul, trSpecht_single, one_mul]

theorem markedTrace_fresh (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (σ : Perm (Fin n)) {a b : Fin n} (ha : a ≠ i) (hb : b ≠ i)
    (hσa : σ a = a) (hσb : σ b = b) :
    markedTrace p z i Q (swap a i * σ) = markedTrace p z i Q (swap b i * σ) := by
  have hc : swap a b * σ = σ * swap a b := by
    have h := swap_apply_apply σ a b
    rw [hσa, hσb] at h
    exact eq_mul_inv_iff_mul_eq.mp h
  have hi := swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)
  have he : swap a b * (swap a i * σ) * (swap a b)⁻¹ = swap b i * σ := by
    have h := swap_apply_apply (swap a b) a i
    rw [swap_apply_left, hi, swap_inv] at h
    rw [← mul_assoc, mul_assoc _ σ, swap_inv, ← hc, ← mul_assoc, ← h]
  have h := markedTrace_relabel p z i Q (swap a i * σ) (swap a b)
  rw [he, hi] at h
  exact h.symm

theorem markedTrace_mul_X (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (σ : Perm (Fin n)) :
    markedTrace p z i (Q * X) σ =
      z * ∑ a ∈ univ.erase i, markedTrace p z i Q (swap a i * σ) := by
  rw [markedTrace, map_mul, aeval_X, mul_assoc, markedStar, smul_mul_assoc, mul_smul_comm,
    trSpecht_smul, mul_div_assoc]
  congr 1
  rw [starSum, sum_mul, mul_sum, trSpecht_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [markedTrace, markedStar, starSum, single_mul_single, mul_one]

/-- One insertion using a previously fixed letter. The active set includes the
distinguished label and may include any number of other fixed labels. -/
theorem markedTrace_insert (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (σ : Perm (Fin n)) (A : Finset (Fin n)) (hi : i ∈ A)
    (hσ : σ.supportFinset ⊆ A) {j : Fin n} (hj : j ∉ A) :
    markedTrace p z i (Q * X) σ =
      z * (((n - A.card : ℕ) : ℂ) * markedTrace p z i Q (swap j i * σ) +
        ∑ a ∈ A.erase i, markedTrace p z i Q (swap a i * σ)) := by
  have hs : univ.erase i = (univ \ A) ∪ A.erase i := by
    ext x
    by_cases hx : x = i
    · simp [hx, hi]
    · by_cases h : x ∈ A <;> simp [hx, h]
  have hd : Disjoint (univ \ A) (A.erase i) :=
    disjoint_left.2 fun _ hx ha => (mem_sdiff.1 hx).2 (mem_erase.1 ha).2
  have hf : ∀ a ∉ A, σ a = a :=
    fun a ha => Perm.notMem_supportFinset_iff.mp fun h => ha (hσ h)
  rw [markedTrace_mul_X, hs, sum_union hd]
  have hcard : (univ \ A).card = n - A.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have he : ∀ a ∈ univ \ A, markedTrace p z i Q (swap a i * σ) =
      markedTrace p z i Q (swap j i * σ) := by
    intro a ha
    have hnot := (mem_sdiff.1 ha).2
    exact markedTrace_fresh p z i Q σ (fun e => hnot (e.symm ▸ hi))
      (fun e => hj (e.symm ▸ hi)) (hf a hnot) (hf j hj)
  rw [sum_congr rfl he, sum_const, hcard, nsmul_eq_mul]

end Lieb.Tableau
