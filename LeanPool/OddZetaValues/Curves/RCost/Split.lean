/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.BealConjecture.Transcendence.Curves.Cover.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A trivializing cover

For R's small-twist height estimate, we only need a weak notion of splitting:
a cover `T` together with `deg A` maps over the punctured line to `A`, bijective
on geometric fibers as a family. No geometrically connected or group condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace Cover

open Function

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}

/-- Pull back a point, recording that it lies in the same fiber. -/
def pullFiber (f : A →ₐ[L.R] T) {K : Type*} [CommRing K] {ι : k →+* K} {x : K}
    (p : T.Fiber ι x) : A.Fiber ι x :=
  ⟨pull f p.val, (z_pull ..).trans p.property⟩

@[simp]
theorem pullFiber_apply (f : A →ₐ[L.R] T) {K : Type*} [CommRing K]
    {ι : k →+* K} {x : K} (p : T.Fiber ι x) (a : A) :
    (pullFiber f p).val a = p.val (f a) := rfl

/--
The condition `∀ {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {x : K} (p : T.Fiber ι x),
Bijective (fun i => …` in the `Cover` construction.
-/
def Splits {I : Type*} (f : I → A →ₐ[L.R] T) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {x : K}
    (p : T.Fiber ι x), Bijective (fun i => pullFiber (f i) p)

/-- The condition `∃ f : Fin A.deg → A →ₐ[L.R] T, Splits f` in the `Cover` construction. -/
def SplitBy (A T : Cover L) : Prop :=
  ∃ f : Fin A.deg → A →ₐ[L.R] T, Splits f

/-- Only a weak regularity criterion. Obeys no chosen action condition. -/
def Regular (T : Cover L) : Prop := T.SplitBy T ∧ T.deg ≠ 0

theorem Splits.splitBy {I : Type*} {f : I → A →ₐ[L.R] T} (h : Splits f)
    (hi : I ≃ Fin A.deg) : A.SplitBy T :=
  ⟨fun i => f (hi.symm i), fun p => (h p).comp hi.symm.bijective⟩

end Cover
end OAI.NumberTheory.Transcendence.Curves
