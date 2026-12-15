/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Rooted.Orientation

/-! Exact one-leaf marginalization for a finite parent-oriented graph.
The only estimate is the genuine nonnegative label row bound. -/

@[expose] public section

namespace C183Rooted
noncomputable section
universe u v

variable {V : Type u} [DecidableEq V] {A : Type v}

open Classical Finset C183Coeff C183Penrose in
/-- Extend labels from `S` to the full vertex type using `z` outside `S`. -/
def extendLabels (S : Finset V) (z : A) (ys : ↥S → A) (i : V) : A :=
  if h : i∈S then ys ⟨i,h⟩ else z

open Classical Finset C183Coeff C183Penrose in
/-- The equivalence that extends a labeling of the remaining vertices by a label for `e`. -/
def attachLeafLabels (S : Finset V) (e : V) (he : e ∈ S) :
    ((↥(S.erase e)→A)×A)≃(↥S→A) where
  toFun y := fun i=>if hi : i.val=e then y.2 else y.1 ⟨i.val,mem_erase.mpr ⟨hi,i.property⟩⟩
  invFun y := (fun i=>y ⟨i.val,mem_of_mem_erase i.property⟩,y ⟨e,he⟩)
  left_inv x := by
    apply Prod.ext
    · funext i
      have he' := (mem_erase.mp i.property).1
      simp [he']
    · simp
  right_inv y := by
    funext i
    by_cases hi : i.val=e
    · have q : i=⟨e,he⟩ := Subtype.ext hi
      subst i
      simp
    · simp [hi]

open Classical Finset C183Coeff C183Penrose in
theorem attach_preserves_old_label (S : Finset V) (e : V) (he : e ∈ S)
    (z : A) (y : (↥(S.erase e) → A) × A) {i : V} (ne : i ≠ e) :
    extendLabels S z (attachLeafLabels S e he y) i=extendLabels (S.erase e) z y.1 i := by
  by_cases hi : i∈S
  · have h2 := mem_erase.mpr ⟨ne,hi⟩
    unfold extendLabels
    rw [dite_eq_left hi,dite_eq_left h2]
    change (if h : i=e then y.2 else y.1 ⟨i,mem_erase.mpr ⟨h,hi⟩⟩)=_
    rw [dite_eq_right ne]
  · have h2 : i∉S.erase e := fun h=>hi (mem_of_mem_erase h)
    simp [extendLabels,hi,h2]

open Classical Finset C183Coeff C183Penrose in
theorem attach_new_label (S : Finset V) (e : V) (he : e ∈ S)
    (z : A) (y : (↥(S.erase e) → A) × A) :
    extendLabels S z (attachLeafLabels S e he y) e=y.2 := by
  unfold extendLabels
  rw [dite_eq_left he]
  simp [attachLeafLabels]

open Classical Finset C183Coeff C183Penrose in
/-- The product over `S` of the weight of each vertex's parent label and its own label. -/
def parentProduct (w : A → A → ℝ) (par : V → V) (S : Finset V) (z : A) (ys : ↥S → A) : ℝ :=
  ∏ i∈S,w (extendLabels S z ys (par i)) (extendLabels S z ys i)

open Classical Finset C183Coeff C183Penrose in
theorem parent_leaf_product_factor (w : A → A → ℝ) (par : V → V)
    (S : Finset V) (e : V) (he : e ∈ S) (z : A) (y : (↥(S.erase e) → A) × A)
    (pMiss : ∀ i ∈ S, par i ≠ e) :
    parentProduct w par S z (attachLeafLabels S e he y)=
      w (extendLabels (S.erase e) z y.1 (par e)) y.2 *
        parentProduct w par (S.erase e) z y.1 := by
  unfold parentProduct
  rw [←prod_erase_mul _ _ he,mul_comm,
    attach_preserves_old_label S e he z y (pMiss e he),attach_new_label]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [attach_preserves_old_label S e he z y (pMiss i (mem_of_mem_erase hi)),
    attach_preserves_old_label S e he z y (mem_erase.mp hi).1]

variable [Fintype A]

open Classical Finset C183Coeff C183Penrose in
theorem exact_parent_leaf_marginal (w : A → A → ℝ) (par : V → V)
    (S : Finset V) (e : V) (he : e ∈ S) (z : A)
    (pMiss : ∀ i ∈ S, par i ≠ e) :
    (∑ y : ↥S→A,parentProduct w par S z y)=
      ∑ x : ↥(S.erase e)→A,
        (∑ a : A,w (extendLabels (S.erase e) z x (par e)) a)*
          parentProduct w par (S.erase e) z x := by
  rw [←(attachLeafLabels S e he).sum_comp (parentProduct w par S z)]
  simp_rw [parent_leaf_product_factor w par S e he z _ pMiss]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]

open Classical Finset C183Coeff C183Penrose in
theorem parent_label_mass_pays_row_power (w : A → A → ℝ) (wn : ∀ a b, 0 ≤ w a b)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (row : ∀ a, ∑ b : A, w a b ≤ ρ)
    (par : V → V) (depth : V → ℕ) (S : Finset V) (z : A)
    (dec : ∀ i ∈ S, depth (par i) < depth i) :
    (∑ y : ↥S→A,parentProduct w par S z y)≤ρ^S.card := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases nil : S=∅
  · subst S
    simp [parentProduct]
  · have non : S.Nonempty := nonempty_iff_ne_empty.mpr nil
    have im : (S.image depth).Nonempty := non.image _
    obtain ⟨e,he,eq⟩ := mem_image.mp (max'_mem _ im)
    have top (i : V) (hi : i∈S) : depth i≤depth e := by
      rw [eq]
      exact le_max' _ _ (mem_image_of_mem _ hi)
    have pm (i : V) (hi : i∈S) : par i≠e := by
      intro h
      have lt := dec i hi
      rw [h] at lt
      exact (not_lt_of_ge (top i hi)) lt
    rw [exact_parent_leaf_marginal w par S e he z pm]
    have sub : S.erase e⊂S := erase_ssubset he
    have small := ih (S.erase e) sub (fun i hi=>dec i (mem_of_mem_erase hi))
    have nneg (y : ↥(S.erase e)→A) : 0≤parentProduct w par (S.erase e) z y :=
      prod_nonneg (fun _ _=>wn _ _)
    calc
      _≤∑ y : ↥(S.erase e)→A,ρ*parentProduct w par (S.erase e) z y :=
        sum_le_sum (fun y _=>mul_le_mul_of_nonneg_right (row _) (nneg y))
      _=ρ*(∑ y : ↥(S.erase e)→A,parentProduct w par (S.erase e) z y) := by rw [mul_sum]
      _≤ρ*ρ^(S.erase e).card := mul_le_mul_of_nonneg_left small ρ0
      _=ρ^S.card := by rw [←card_erase_add_one he,pow_succ,mul_comm]

end
end C183Rooted
