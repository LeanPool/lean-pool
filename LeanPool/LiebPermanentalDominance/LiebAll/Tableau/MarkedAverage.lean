/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Insertion
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.StarEigen

/-!
# Averaging over the marked label

The sum of a polynomial over all stars is central. Its normalized trace therefore
factors out when the star is multiplied by a permutation. The same argument at
degrees one and two yields exact content moment formulas.
-/

public section

namespace Lieb.Tableau

open Equiv Finset MonoidAlgebra Polynomial

variable {n : ℕ}

theorem relabel_mul_single (τ : Perm (Fin n)) (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    relabel τ a * single τ 1 = single τ 1 * a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add a b ha hb => rw [map_add, add_mul, ha, hb, mul_add]
  | single σ z =>
    rw [relabel, domCongr_single, MulAut.conj_apply, single_mul_single, single_mul_single,
      inv_mul_cancel_right, mul_one, one_mul]

theorem central_of_relabel {a : MonoidAlgebra ℂ (Perm (Fin n))}
    (h : ∀ τ, relabel τ a = a) (b : MonoidAlgebra ℂ (Perm (Fin n))) : b * a = a * b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, mul_zero]
  | add b c hb hc => rw [add_mul, hb, hc, mul_add]
  | single σ z =>
    have hs := relabel_mul_single σ a
    rw [h σ] at hs
    rw [show single σ z = z • single σ (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
      smul_mul_assoc, mul_smul_comm, hs]

theorem trSpecht_factor (p : Nat.Partition n) {a : MonoidAlgebra ℂ (Perm (Fin n))}
    (h : ∀ τ, relabel τ a = a) (σ : Perm (Fin n)) :
    trSpecht p (a * single σ 1) = trSpecht p a * (spechtChar p σ / spechtChar p 1) := by
  obtain ⟨t, ht⟩ := exists_smul_of_central p a (central_of_relabel h)
  have h1 : trSpecht p a = t * spechtChar p 1 := by
    rw [trSpecht, ht, map_smul, LinearMap.trace_id, ← spechtChar_one_eq_finrank', smul_eq_mul]
  have h2 : spechtAct p (a * single σ 1) = t • spechtAct p (single σ 1) := by
    rw [spechtAct_mul, ht]
    ext v
    simp
  rw [h1, mul_assoc, mul_div_cancel₀ _ (spechtChar_one_ne_zero' p), trSpecht, h2, map_smul,
    smul_eq_mul]
  change t * trSpecht p (single σ 1) = _
  rw [trSpecht_single, one_mul]

theorem sum_markedTrace (p : Nat.Partition n) (z : ℂ) (Q : ℂ[X]) (σ : Perm (Fin n)) :
    ∑ i, markedTrace p z i Q σ =
      (∑ i, markedTrace p z i Q 1) * (spechtChar p σ / spechtChar p 1) := by
  let a := fun i : Fin n => aeval (markedStar z i) Q
  have h : ∀ τ, relabel τ (∑ i, a i) = ∑ i, a i := by
    intro τ
    simp only [a, map_sum, relabel_poly, relabel_markedStar]
    exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  simp only [markedTrace, ← MonoidAlgebra.one_def, mul_one, ← sum_div, ← trSpecht_sum,
    ← sum_mul]
  rw [trSpecht_factor p h, div_mul_eq_mul_div]

theorem markedTrace_fixed (p : Nat.Partition n) (z : ℂ) (Q : ℂ[X]) (σ : Perm (Fin n))
    {i j : Fin n} (hi : σ i = i) (hj : σ j = j) :
    markedTrace p z i Q σ = markedTrace p z j Q σ := by
  have h := swap_apply_apply σ i j
  rw [hi, hj] at h
  have h' := markedTrace_relabel p z i Q σ (swap i j)
  rw [swap_apply_left, eq_mul_inv_iff_mul_eq.mp h, mul_inv_cancel_right] at h'
  exact h'.symm

theorem sum_markedTrace_one (p : Nat.Partition n) (z : ℂ) (Q : ℂ[X]) (j : Fin n) :
    ∑ i, markedTrace p z i Q 1 = n * markedTrace p z j Q 1 := by
  rw [sum_congr rfl (fun i _ => markedTrace_fixed p z Q 1 (i := i) (j := j) rfl rfl),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The fixed-label endpoint identity before scaling by the falling factorial. -/
theorem markedTrace_fixed_average (p : Nat.Partition n) (z : ℂ) (Q : ℂ[X]) (σ : Perm (Fin n))
    (A : Finset (Fin n)) (hσ : σ.supportFinset ⊆ A) {j : Fin n} (hj : j ∉ A) :
    ((n - A.card : ℕ) : ℂ) * markedTrace p z j Q σ =
      n * markedTrace p z j Q 1 * (spechtChar p σ / spechtChar p 1) -
        ∑ i ∈ A, markedTrace p z i Q σ := by
  have hf : ∀ i ∉ A, σ i = i :=
    fun i hi => Perm.notMem_supportFinset_iff.mp fun h => hi (hσ h)
  have h := sum_markedTrace p z Q σ
  rw [sum_markedTrace_one p z Q j, ← sum_sdiff (subset_univ A),
    sum_congr rfl (fun i hi => markedTrace_fixed p z Q σ (hf i (mem_sdiff.1 hi).2) (hf j hj)),
    sum_const, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact eq_sub_of_add_eq h

theorem trSpecht_of_scalar (p : Nat.Partition n) {a : MonoidAlgebra ℂ (Perm (Fin n))} {t : ℂ}
    (h : a * centralIdempotent p = t • centralIdempotent p) :
    trSpecht p a / spechtChar p 1 = t := by
  have hi : trSpecht p (centralIdempotent p) = spechtChar p 1 := by
    have hv := trSpecht_centralIdempotent_mul p 1
    rw [mul_one, MonoidAlgebra.one_def, trSpecht_single, one_mul] at hv
    exact hv
  rw [← trSpecht_mul_idem, h, trSpecht_smul, hi, mul_div_cancel_right₀ _
    (spechtChar_one_ne_zero' p)]

theorem markedTrace_X (p : Nat.Partition n) (z : ℂ) (j : Fin n) :
    n * markedTrace p z j X 1 = z * (2 * contentSum p) := by
  rw [← sum_markedTrace_one]
  simp only [markedTrace, aeval_X, ← MonoidAlgebra.one_def, mul_one, markedStar, ← sum_div,
    ← trSpecht_sum, ← mul_sum, trSpecht_smul, mul_div_assoc]
  exact congrArg (z * ·) (trSpecht_of_scalar p (starTotal_mul_idem p))

theorem markedTrace_X_sq (p : Nat.Partition n) (z : ℂ) (j : Fin n) :
    n * markedTrace p z j (X ^ 2) 1 = z ^ 2 * starSqValue p := by
  rw [← sum_markedTrace_one]
  simp only [markedTrace, map_pow, aeval_X, ← MonoidAlgebra.one_def, mul_one, markedStar,
    _root_.smul_pow, ← sum_div, ← trSpecht_sum, ← mul_sum, trSpecht_smul, mul_div_assoc]
  exact congrArg (z ^ 2 * ·) (trSpecht_of_scalar p (starSq_mul_idem p))

end Lieb.Tableau
