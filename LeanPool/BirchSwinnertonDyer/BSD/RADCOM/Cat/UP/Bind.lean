/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Pointed UP links

A `F.Bind A B` is an `F.UPLink` between fixed endpoints. Thus e.g. for
several squares of functors, link operations maintain types strictly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open UP

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}

/-- An ultraproduct link with fixed endpoints: an isomorphism from `F.ob` of the class of the family
`A` to `B`. -/
structure Bind (F : (UP U C).Map D) (A : ∀ i, (C i).Ob) (B : D.Ob) where
  fits : Fits U A
  dom : F.Dom (UP.ob U A)
  /-- The isomorphism from the image of the ultraproduct object of `A` to `B`. -/
  iso : D.Arr
  iso_on : iso :ₒ F.ob (UP.ob U A) ⟶ B
  isIso : iso.Iso

variable {F : (UP U C).Map D} {A : ∀ i, (C i).Ob} {B : D.Ob}

/-- The ultraproduct link underlying a binding. -/
def Bind.link (b : F.Bind A B) : F.UPLink := { b with src := A, tgt := B }

@[simp] lemma Bind.src_link (b : F.Bind A B) : b.link.src = A := rfl
@[simp] lemma Bind.tgt_link (b : F.Bind A B) : b.link.tgt = B := rfl

/-- An ultraproduct link viewed as a binding between its own source and target. -/
def UPLink.bind (l : F.UPLink) : F.Bind l.src l.tgt := { l with }

@[simp] lemma UPLink.link_bind (l : F.UPLink) : l.bind.link = l := rfl

/-- A link with source equal to `A` and target equal to `B`, viewed as a binding from `A` to `B`. -/
def Bind.mk' (l : F.UPLink) (ha : l.src = A) (hb : l.tgt = B) : F.Bind A B := by
  subst A B; exact l.bind

@[simp] lemma Bind.link_mk' (l : F.UPLink) (ha : l.src = A) (hb : l.tgt = B) :
    (Bind.mk' l ha hb).link = l := by
  subst A B; rfl

lemma Bind.ext {b b' : F.Bind A B} (e : b.link = b'.link) : b = b' := by
  rcases b; rcases b'; simp only [Bind.link] at e; cases e; rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
