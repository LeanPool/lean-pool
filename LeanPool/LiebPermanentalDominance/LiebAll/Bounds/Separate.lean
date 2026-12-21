/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Injective
public import Mathlib.Data.Fintype.CardEmbedding

/-! # Separating fixed vertices and compressing to the remainder -/

public section

namespace Lieb.Phase
open Finset Matrix
variable {α β ι : Type*}

open scoped Classical in
/-- The vertices unused by a fixed embedding. -/
abbrev Rest (f : α ↪ ι) := {i // i ∉ Set.range f}

open scoped Classical in
/-- Combines a fixed embedding and an embedding into its complement without label collisions. -/
@[expose] def combine (f : α ↪ ι) (g : β ↪ Rest f) : α ⊕ β ↪ ι where
  toFun := Sum.elim f (fun j => g j)
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (f.injective h)
    · exact ((g y).property ⟨x,h⟩).elim
    · exact ((g x).property ⟨y,h.symm⟩).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext h))

open scoped Classical in
/-- The restriction of a disjoint-sum embedding to the fixed vertices. -/
@[expose] def fixedPart (u : α ⊕ β ↪ ι) : α ↪ ι :=
  ⟨fun x => u (.inl x), fun _ _ h => Sum.inl.inj (u.injective h)⟩

open scoped Classical in
/-- The restriction to the free vertices with values in the complement of the fixed labels. -/
@[expose] def freePart (u : α ⊕ β ↪ ι) : β ↪ Rest (fixedPart u) where
  toFun y := ⟨u (.inr y), by
    rintro ⟨x,h⟩
    have : Sum.inl x = Sum.inr y := u.injective h
    contradiction⟩
  inj' _ _ h := Sum.inr.inj (u.injective (congrArg Subtype.val h))

open scoped Classical in
/-- The equivalence between embeddings of a disjoint sum and fixed embeddings with complementary
free parts. -/
@[expose] def parts : (α ⊕ β ↪ ι) ≃ Σ f : α ↪ ι, β ↪ Rest f where
  toFun u := ⟨fixedPart u, freePart u⟩
  invFun p := combine p.1 p.2
  left_inv u := by ext (i|i) <;> rfl
  right_inv _ := rfl

open scoped Classical in
/-- The equivalence decomposing the vertex set into the image of the fixed embedding and its
complement. -/
noncomputable def partition (f : α ↪ ι) : α ⊕ Rest f ≃ ι :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range f))

variable [Fintype ι] [Fintype α] [DecidableEq ι]

open scoped Classical in
theorem prod_rest (f : α ↪ ι) {R : Type*} [CommMonoid R] (w : ι → R) :
    (∏ i, w i) = (∏ x, w (f x)) * ∏ j : Rest f, w j := by
  rw [← (partition f).prod_comp, Fintype.prod_sum_type]
  rfl

open scoped Classical in
theorem sum_rest (f : α ↪ ι) {R : Type*} [AddCommMonoid R] (w : ι → R) :
    (∑ i, w i) = (∑ x, w (f x)) + ∑ j : Rest f, w j := by
  rw [← (partition f).sum_comp, Fintype.sum_sum_type]
  rfl

open scoped Classical in
theorem Bounded.rest {D : Matrix ι ι ℂ} {M : ℝ} (h : Bounded D M) (f : α ↪ ι) :
    Bounded (D.submatrix (fun i : Rest f => i.val) (fun i : Rest f => i.val)) M := by
  intro x
  let z := fun i => if hi : i ∉ Set.range f then x ⟨i, hi⟩ else 0
  have hz (i : α) : z (f i) = 0 := by simp [z]
  have hx (j : Rest f) : z j = x j := by unfold z; rw [dite_eq_left j.property]
  have he : energy z = energy x := by
    rw [energy, sum_rest f]
    simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, zero_add, hx, energy]
  refine le_trans ?_ ((h z).trans_eq (by rw [he]))
  rw [energy, energy, sum_rest f]
  apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => sq_nonneg _)
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec, mulVec, dotProduct, dotProduct, sum_rest f (fun i => D j i * z i)]
  simp only [hz, hx, mul_zero, sum_const_zero, zero_add, submatrix_apply]

end Lieb.Phase
