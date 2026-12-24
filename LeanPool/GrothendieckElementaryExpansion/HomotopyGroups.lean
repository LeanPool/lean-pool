/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.GrothendieckElementaryExpansion.ElementaryExpansion
public import Mathlib.Algebra.Group.TransferInstance

/-! # Homotopy Groups -/

@[expose] public section

namespace OAI

namespace Grothendieck.GlobularTheory.Model
open CategoryTheory

noncomputable instance homotopyGroupGroup.{v} {C : GlobularTheory.{v}} (X : C.Model)
    (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ) :
    Group (X.HomotopyGroup hC x n) :=
  let base : CellGroupoid X hC n := ⟨X.baseCell hC x n⟩
  let e : End base ≃ (base ⟶ base) := End.homEquiv (X := base)
  e.symm.group

/-- The group homomorphism on based homotopy classes induced by a model morphism. -/
noncomputable def homotopyMapHom.{v} {C : GlobularTheory.{v}} {X Y : C.Model}
    (f : X ⟶ Y) (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ) :
    X.HomotopyGroup hC x n →* Y.HomotopyGroup hC ((underlyingMap f).app 0 x) n where
  toFun := homotopyMap f hC x n
  map_one' := by
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    exact (map_unitCell f hC n (X.baseCell hC x n)).trans
      (congrArg (Y.unitCell hC n) (map_baseCell f hC x n))
  map_mul' a b := by
    induction a using Quot.inductionOn with | h a =>
    induction b using Quot.inductionOn with | h b =>
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    exact map_compCell f hC n b.val a.val _

/-- A weak equivalence induces an isomorphism on each based homotopy group. -/
noncomputable def homotopyGroupIsoOfWeakEquivalence.{v} {C : GlobularTheory.{v}}
    {X Y : C.Model} (f : X ⟶ Y) (hC : C.IsCoherator) (hf : WeakEquivalence hC f)
    (x : X.underlying.Cell 0) (n : ℕ) :
    X.HomotopyGroup hC x n ≃* Y.HomotopyGroup hC ((underlyingMap f).app 0 x) n :=
  MulEquiv.ofBijective (homotopyMapHom f hC x n) (hf.2 x n)

end Grothendieck.GlobularTheory.Model

end OAI
