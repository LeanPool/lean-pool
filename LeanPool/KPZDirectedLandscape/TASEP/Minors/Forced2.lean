/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Expansion in independent optional diagonal weights

The Leibniz product splits over the forced and optional sites. Distributing
the optional product records the subset whose columns are kept. The remaining
columns contribute coordinate vectors and the product of their weights.
-/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private theorem optionalDiagonal_apply_inr {β γ R : Type*} [DecidableEq β] [DecidableEq γ]
    [CommRing R] (w : γ → R) (i : β ⊕ γ) (a : γ) :
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal w) : Matrix (β ⊕ γ) (β ⊕ γ) R) i (Sum.inr a) =
      w a * (1 : Matrix (β ⊕ γ) (β ⊕ γ) R) i (Sum.inr a) := by
  rcases i with b | b
  · simp
  · by_cases h : b = a
    · subst b
      simp
    · simp [h]

private theorem optionalColumnMix_prod {β γ R : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [CommRing R]
    (L : Matrix (β ⊕ γ) (β ⊕ γ) R) (S : Finset γ) (σ : Equiv.Perm (β ⊕ γ)) :
    (∏ i, optionalColumnMix L 1 (Finset.univ \ S) (σ i) i) =
      (∏ b : β, L (σ (Sum.inl b)) (Sum.inl b)) *
        (∏ a ∈ S, L (σ (Sum.inr a)) (Sum.inr a)) *
        ∏ a ∈ Finset.univ \ S, (1 : Matrix (β ⊕ γ) (β ⊕ γ) R) (σ (Sum.inr a)) (Sum.inr a) := by
  rw [Fintype.prod_sum_type]
  simp only [optionalColumnMix, Matrix.of_apply, Finset.mem_sdiff, Finset.mem_univ, true_and,
    ite_not, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.filter_notMem_eq_sdiff, mul_assoc]

/-- Expanding by optional diagonal entries keeps a product of the selected
weights in each term. The coefficient matrices have identity columns exactly
on the selected sites. -/
theorem det_add_optional_weights {β γ R : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [CommRing R]
    (L : Matrix (β ⊕ γ) (β ⊕ γ) R) (w : γ → R) :
    (Matrix.fromBlocks 0 0 0 (Matrix.diagonal w) + L).det =
      ∑ S ∈ (Finset.univ : Finset γ).powerset,
        (∏ a ∈ Finset.univ \ S, w a) * (optionalColumnMix L 1 (Finset.univ \ S)).det := by
  let D : Matrix (β ⊕ γ) (β ⊕ γ) R := Matrix.fromBlocks 0 0 0 (Matrix.diagonal w)
  have hzero (i : β ⊕ γ) (b : β) : D i (Sum.inl b) = 0 := by
    cases i <;> rfl
  have hadd (i : β ⊕ γ) (a : γ) : (D + L) i (Sum.inr a) =
      L i (Sum.inr a) + w a * (1 : Matrix (β ⊕ γ) (β ⊕ γ) R) i (Sum.inr a) := by
    have hw : D i (Sum.inr a) = w a * (1 : Matrix (β ⊕ γ) (β ⊕ γ) R) i (Sum.inr a) :=
      optionalDiagonal_apply_inr w i a
    rw [Matrix.add_apply, hw, add_comm]
  simp only [Matrix.det_apply', Finset.mul_sum]
  change (∑ σ : Equiv.Perm (β ⊕ γ), (Equiv.Perm.sign σ : R) *
    ∏ i, (D + L) (σ i) i) = _
  calc
    _ = ∑ σ : Equiv.Perm (β ⊕ γ), ∑ S ∈ (Finset.univ : Finset γ).powerset,
          (∏ a ∈ Finset.univ \ S, w a) *
            ((Equiv.Perm.sign σ : R) * ∏ i, optionalColumnMix L 1 (Finset.univ \ S) (σ i) i) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.prod_sum_type]
      simp only [hadd, Matrix.add_apply, hzero, zero_add]
      rw [Finset.prod_add, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, optionalColumnMix_prod]
      ac_rfl
    _ = _ := Finset.sum_comm

end KPZDirectedLandscape.TASEP
