/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.DiagramMixer

/-! In row coordinates the scalar mixer acts on the two copies of a
position by X and its adjoint. The order of the blocks in the original
matrix is by variable and letter sign. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open Matrix OAI.KervaireIncidenceCurrent Letters

private structure Slice {A K : Type} (M : Mat A) (p n : K → A) (X : Mat K) : Prop where
  entry : ∀ k l, M (p k) (n l) = X k l
  row : ∀ k y, (∀ l, n l ≠ y) → M (p k) y = 0
  col : ∀ l x, (∀ k, p k ≠ x) → M x (n l) = 0

namespace Slice
variable {A K B : Type} {M : Mat A} {p n : K → A} {X : Mat K}

private theorem full (X : Mat K) : Slice X id id X :=
  ⟨fun _ _ => rfl, fun _ y h => (h y rfl).elim, fun _ x h => (h x rfl).elim⟩

private theorem adj (h : Slice M p n X) : Slice (star M) n p (star X) where
  entry k l := by rw [Matrix.star_apply, h.entry, Matrix.star_apply]
  row k y hy := by rw [Matrix.star_apply, h.col k y hy, star_zero]
  col l x hx := by rw [Matrix.star_apply, h.row l x hx, star_zero]

private theorem upper (h : Slice M p n X) (N : Mat B) :
    Slice (OAI.KervaireIncidenceCurrent.diag M N)
      (fun k => .inl (p k)) (fun k => .inl (n k)) X where
  entry := h.entry
  row := by
    rintro k (y|y) hy
    · exact h.row k y (fun l he => hy l (congrArg Sum.inl he))
    · rfl
  col := by
    rintro l (x|x) hx
    · exact h.col l x (fun k he => hx k (congrArg Sum.inl he))
    · rfl

private theorem lower (h : Slice M p n X) (N : Mat B) :
    Slice (OAI.KervaireIncidenceCurrent.diag N M)
      (fun k => .inr (p k)) (fun k => .inr (n k)) X where
  entry := h.entry
  row := by
    rintro k (y|y) hy
    · rfl
    · exact h.row k y (fun l he => hy l (congrArg Sum.inr he))
  col := by
    rintro l (x|x) hx
    · rfl
    · exact h.col l x (fun k he => hx k (congrArg Sum.inr he))

private theorem exchange (h : Slice M p n X) :
    Slice (Fixed.exchange M) (fun k => .inl (p k)) (fun k => .inr (n k)) X where
  entry := h.entry
  row := by
    rintro k (y|y) hy
    · rfl
    · exact h.row k y (fun l he => hy l (congrArg Sum.inr he))
  col := by
    rintro l (x|x) hx
    · exact h.col l x (fun k he => hx k (congrArg Sum.inl he))
    · rfl

private theorem block {ι : Type} [DecidableEq ι] {E : ι → Type}
    (F : ∀ i, Mat (E i)) (i : ι) {p n : K → E i} (h : Slice (F i) p n X) :
    Slice (blockDiagonal' F) (fun k => ⟨i, p k⟩) (fun k => ⟨i, n k⟩) X where
  entry k l := by rw [blockDiagonal'_apply_eq, h.entry]
  row := by
    rintro k ⟨j, y⟩ hy
    by_cases e : i = j
    · subst j
      rw [blockDiagonal'_apply_eq]
      exact h.row k y (fun l he => hy l (congrArg (Sigma.mk i) he))
    · exact blockDiagonal'_apply_ne _ _ _ e
  col := by
    rintro l ⟨j, x⟩ hx
    by_cases e : j = i
    · subst j
      rw [blockDiagonal'_apply_eq]
      exact h.col l x (fun k he => hx k (congrArg (Sigma.mk i) he))
    · exact blockDiagonal'_apply_ne _ _ _ e

private theorem relabel (h : Slice M p n X) (e : A ≃ B) :
    Slice (Matrix.reindex e e M) (fun k => e (p k)) (fun k => e (n k)) X where
  entry k l := by simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_apply_apply, h.entry]
  row k y hy := by
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exact h.row k y (fun l he => hy l (congrArg e he))
  col l x hx := by
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exact h.col l x (fun k he => hx k (congrArg e he))

end Slice

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype V] [Fintype D]
  (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
  (X : unitary (Fixed.Inputs C.Copies))

private def repeated (j : Fin m) : Mat (AuxCopies rows C.Copies j) :=
  blockDiagonal' (fun a : Aux rows j => X.val (auxRow rows j a))

private def returnBlock (j : Fin m) : Mat (Half rows C.Copies j) :=
  OAI.KervaireIncidenceCurrent.diag (X.val j)
    (OAI.KervaireIncidenceCurrent.diag (C.repeated X j) (star (C.repeated X j)))

private theorem lift_slice {K : Type} (j : Fin m) (f : K → Half rows C.Copies j)
    {N : Mat K} (h : Slice (C.returnBlock X j) f f N) :
    Slice (C.dartMixer hw X) (fun k => C.letterEquiv hw ⟨j, .inl (f k)⟩)
      (fun k => C.letterEquiv hw ⟨j, .inr (f k)⟩) N :=
  (Slice.block (fun t => Fixed.exchange (C.returnBlock X t)) j h.exchange).relabel
    (C.letterEquiv hw)

omit [Fintype D] in
private theorem copy_slice (j i : Fin m) (p : (rows i).Occ j (-1)) :
    Slice (C.repeated X j) (fun k => ⟨⟨i, p⟩, k⟩) (fun k => ⟨⟨i, p⟩, k⟩) (X.val i) :=
  Slice.block (fun a : Aux rows j => X.val (auxRow rows j a)) ⟨i, p⟩ (Slice.full _)

private theorem position (j i : Fin m) (p : (rows i).Pos)
    (f : C.Copies i → Half rows C.Copies j)
    (hf : ∀ k, byColor C.Copies hw ⟨j, f k⟩ = ⟨i, k, p⟩)
    (h : Slice (C.returnBlock X j) f f
      (if (rows i).sign p = 1 then X.val i else star (X.val i))) :
    Slice (C.dartMixer hw X) (fun k => C.addressEquiv hw (.inl ⟨i, k, p⟩))
      (fun k => C.addressEquiv hw (.inr ⟨i, k, p⟩)) (X.val i) := by
  classical
  have H := C.lift_slice hw X j f h
  have e (z) : C.letterEquiv hw z = C.addressEquiv hw (signed C.Copies hw z) := rfl
  simp only [e, signed_pos, signed_neg, hf] at H
  by_cases hp : (rows i).sign p = 1
  · simp only [forward, hp, ↓reduceIte] at H
    exact H
  · simp only [forward, hp, ↓reduceIte] at H
    have H' := H.adj
    rw [C.dartMixer_star, star_star] at H'
    exact H'

/-- Every row position gives the same block, including positions where
the two disk orientations are interchanged by the letter sign. -/
private theorem row_slice (i : Fin m) (p : (rows i).Pos) :
    Slice (C.dartMixer hw X) (fun k => C.addressEquiv hw (.inl ⟨i, k, p⟩))
      (fun k => C.addressEquiv hw (.inr ⟨i, k, p⟩)) (X.val i) := by
  suffices ∀ a : Address rows (fun _ => Unit),
      Slice (C.dartMixer hw X) (fun k => C.addressEquiv hw (.inl ⟨a.1, k, a.2.2⟩))
        (fun k => C.addressEquiv hw (.inr ⟨a.1, k, a.2.2⟩)) (X.val a.1) from this ⟨i, (), p⟩
  intro a
  obtain ⟨⟨j, _ | ⟨⟨t, q⟩, _⟩ | ⟨⟨t, q⟩, _⟩⟩, rfl⟩ :=
    (byColor (fun _ => Unit) hw).surjective a
  · rw [byColor_extra]
    refine C.position hw X j j _ Sum.inl (fun _ => rfl) ?_
    simp only [show (rows j).sign (matchOcc hw j j (.inl ⟨(), rfl⟩)).val = 1 from
      (matchOcc hw j j (.inl ⟨(), rfl⟩)).property.2, ↓reduceIte]
    exact (Slice.full (X.val j)).upper
      (OAI.KervaireIncidenceCurrent.diag (C.repeated X j) (star (C.repeated X j)))
  · rw [byColor_first]
    refine C.position hw X j t _ (fun k => .inr (.inl ⟨⟨t, q⟩, k⟩)) (fun _ => rfl) ?_
    simp only [(matchOcc hw t j (.inr q)).property.2, ↓reduceIte]
    exact ((C.copy_slice X j t q).upper (star (C.repeated X j))).lower (X.val j)
  · rw [byColor_second]
    refine C.position hw X j t _ (fun k => .inr (.inr ⟨⟨t, q⟩, k⟩)) (fun _ => rfl) ?_
    simp only [q.property.2, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    exact ((C.copy_slice X j t q).adj.lower (C.repeated X j)).lower (X.val j)

theorem mixer_pp (a b : Address rows C.Copies) :
    C.dartMixer hw X (C.addressEquiv hw (.inl a)) (C.addressEquiv hw (.inl b)) = 0 := by
  refine (C.row_slice hw X a.1 a.2.2).row a.2.1 _ (fun _ he => ?_)
  cases (C.addressEquiv hw).injective he

theorem mixer_nn (a b : Address rows C.Copies) :
    C.dartMixer hw X (C.addressEquiv hw (.inr a)) (C.addressEquiv hw (.inr b)) = 0 := by
  refine (C.row_slice hw X b.1 b.2.2).col b.2.1 _ (fun _ he => ?_)
  cases (C.addressEquiv hw).injective he

theorem mixer_pn_ne (a b : Address rows C.Copies) (h : a.1 ≠ b.1) :
    C.dartMixer hw X (C.addressEquiv hw (.inl a)) (C.addressEquiv hw (.inr b)) = 0 := by
  refine (C.row_slice hw X a.1 a.2.2).row a.2.1 _ (fun _ he => h ?_)
  have e := Sum.inr.inj ((C.addressEquiv hw).injective he)
  have hr := congrArg Sigma.fst e
  exact hr

theorem mixer_np_ne (a b : Address rows C.Copies) (h : a.1 ≠ b.1) :
    C.dartMixer hw X (C.addressEquiv hw (.inr a)) (C.addressEquiv hw (.inl b)) = 0 := by
  rw [← C.dartMixer_star hw X, Matrix.star_apply, C.mixer_pn_ne hw X b a (Ne.symm h), star_zero]

theorem mixer_pn (i : Fin m) (k l : C.Copies i) (p q : (rows i).Pos) :
    C.dartMixer hw X (C.addressEquiv hw (.inl ⟨i, k, p⟩)) (C.addressEquiv hw (.inr ⟨i, l, q⟩)) =
      if p = q then X.val i k l else 0 := by
  split
  · subst q
    exact (C.row_slice hw X i p).entry k l
  · rename_i h
    refine (C.row_slice hw X i p).row k _ (fun _ he => h ?_)
    have e := Sum.inr.inj ((C.addressEquiv hw).injective he)
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj e).2)

theorem mixer_np (i : Fin m) (k l : C.Copies i) (p q : (rows i).Pos) :
    C.dartMixer hw X (C.addressEquiv hw (.inr ⟨i, k, p⟩)) (C.addressEquiv hw (.inl ⟨i, l, q⟩)) =
      if p = q then star (X.val i l k) else 0 := by
  rw [← C.dartMixer_star hw X, Matrix.star_apply, C.mixer_pn hw X i l k q p]
  by_cases h : p = q
  · subst q; simp
  · simp [h, Ne.symm h]

end IdentitySystem.Diagrams.ClosedDiagram
