/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootExceptions

/-! Two counting arguments for translated sets of good tuples. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral

variable {α β γ : Type} [Fintype γ] {X : Finset α} {Y : Finset β} {L : ℕ}

theorem common_fibre (xn : X.Nonempty) (yn : Y.Nonempty) (f : α → β → γ)
    (inj : ∀ x ∈ X, Function.Injective (f x)) (bd : Fintype.card γ ≤ L * Y.card) :
    ∃ Z ⊆ X, X.card ≤ L * Z.card ∧
      ∀ x ∈ Z, ∀ z ∈ Z, ∃ w ∈ Y, ∃ w' ∈ Y, f x w = f z w' := by
  classical
  obtain ⟨F, sub, sz, same⟩ := large_fiber (X ×ˢ Y) (xn.product yn) (fun p => f p.1 p.2)
  have ext : Set.InjOn Prod.fst (F : Set (α × β)) := by
    rintro ⟨x, w⟩ a ⟨z, w'⟩ b (e : x = z)
    subst z
    exact Prod.ext rfl (inj x (mem_product.mp (sub a)).1 (same _ a _ b))
  refine ⟨F.image Prod.fst,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (sub hp)).1
  · rw [card_image_of_injOn ext]
    rw [card_product] at sz
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr yn)
    exact (sz.trans (Nat.mul_le_mul_right _ bd)).trans_eq (by ring)
  intro x hx z hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
  exact ⟨_, (mem_product.mp (sub hp)).2, _, (mem_product.mp (sub hq)).2, same _ hp _ hq⟩

theorem packed_fibres (X : Finset α) (yn : Y.Nonempty) (f : α → β → γ)
    (inj : ∀ x ∈ X, Function.Injective (f x)) (bd : Fintype.card γ ≤ L * Y.card) :
    ∃ Z ⊆ X, Z.card ≤ L ∧ ∀ x ∈ X, ∃ z ∈ Z, ∃ w ∈ Y, ∃ w' ∈ Y, f x w = f z w' := by
  classical
  let ok := fun Z : Finset α =>
    ∀ x ∈ Z, ∀ z ∈ Z, ∀ w ∈ Y, ∀ w' ∈ Y, f x w = f z w' → x = z
  let F := X.powerset.filter ok
  have empty : ∅ ∈ F := by simp [F, ok]
  obtain ⟨Z, hZ, maximal⟩ := exists_max_image F Finset.card ⟨_, empty⟩
  have sub := mem_powerset.mp (mem_filter.mp hZ).1
  have dis := (mem_filter.mp hZ).2
  let g : ↥Z × ↥Y → γ := fun p => f p.1.val p.2.val
  have gi : Function.Injective g := by
    rintro ⟨x, w⟩ ⟨z, w'⟩ e
    have d : x = z := Subtype.ext (dis _ x.property _ z.property _ w.property _ w'.property e)
    subst z
    exact Prod.ext rfl (Subtype.ext (inj _ (sub x.property) e))
  have card := Fintype.card_le_of_injective g gi
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at card
  refine ⟨Z, sub, Nat.le_of_mul_le_mul_right (card.trans bd) (card_pos.mpr yn),?_⟩
  intro x hx
  by_contra! away
  obtain ⟨w, hw⟩ := yn
  have fresh : x ∉ Z := fun p => away x p w hw w hw rfl
  have more : insert x Z ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub),?_⟩
    intro y hy z hz r hr s hs eq
    rcases mem_insert.mp hy with rfl|a <;> rcases mem_insert.mp hz with rfl|b
    · rfl
    · exact (away _ b _ hr _ hs eq).elim
    · exact (away _ a _ hs _ hr eq.symm).elim
    exact dis _ a _ b _ hr _ hs eq
  have q := maximal _ more
  rw [card_insert_of_notMem fresh] at q
  omega

end BGT.Root
