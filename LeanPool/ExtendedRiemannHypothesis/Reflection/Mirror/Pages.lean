/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorPrice.Basic

/-!
# Shared sites of two pages of the plane

Definitions for ERH manuscript, Chapter on reflection by a controlled permutation
(`t:mirror`). Two abstract copies of the plane called *pages* are identified along a finite
set of *controls* in the closed lower half-plane; the mirror argument forces distance 2
between the two copies of `tip`.

Internally to the mirror proof we use `OAI.NumberTheory.Transcendence`'s `TensorPrice.Price`,
  in *bits* rather than
the manuscript's *nats*. Thus a wire binary diagonal has price equal to the distance.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open scoped Classical in
/-- Sites of the two pages glued along `S`. -/
abbrev Pages (S : Finset Plane) := Plane ⊕ {x : Plane // x ∉ S}

open scoped Classical in
/-- First page inclusion. -/
def page1 (S : Finset Plane) (x : Plane) : Pages S := .inl x

open scoped Classical in
/-- Second page inclusion. -/
def page2 (S : Finset Plane) (x : Plane) : Pages S :=
  if h : x ∈ S then .inl x else .inr ⟨x, h⟩

open scoped Classical in
/-- Common retraction, folding the two pages onto one. -/
def foldPages {S : Finset Plane} : Pages S → Plane := Sum.elim id Subtype.val

variable {S : Finset Plane} {x : Plane}

open scoped Classical in
lemma page_eq (hx : x ∈ S) : page1 S x = page2 S x := by simp [page1, page2, hx]

open scoped Classical in
lemma page2_of_notMem (hx : x ∉ S) : page2 S x = .inr ⟨x, hx⟩ := by simp [page2, hx]

open scoped Classical in
@[simp] lemma fold_page1 : foldPages (page1 S x) = x := rfl

open scoped Classical in
@[simp] lemma fold_page2 : foldPages (page2 S x) = x := by
  unfold page2; split <;> rfl

open scoped Classical in
/-- Site whose two copies are to separate maximally. -/
def tip : Plane := !₂[0,1]

open scoped Classical in
@[simp] lemma tip_zero : tip 0 = 0 := by simp [tip]

open scoped Classical in
@[simp] lemma tip_one : tip 1 = 1 := by simp [tip]

open scoped Classical in
@[simp] lemma norm_tip : ‖tip‖ = 1 := by
  simp [tip, EuclideanSpace.norm_eq, Fin.sum_univ_two]

open scoped Classical in
/-- Geometric assumptions on the controls for the first stage of the mirror argument
(achieving distance 2 at `tip`). -/
structure Controls (S : Finset Plane) : Prop where
  origin : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  nontrivial : (S : Set Plane).Nontrivial

open scoped Classical in
lemma Controls.tip_notMem (h : Controls S) : tip ∉ S := by
  intro ht; have := h.lower _ ht; norm_num at this

open scoped Classical in
/-- Width of a finite set of sites. -/
def wid {K X : Type} [Field K] (p : Price K X) (A : Finset X) :=
  p.width (fun i : A => i.val)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
