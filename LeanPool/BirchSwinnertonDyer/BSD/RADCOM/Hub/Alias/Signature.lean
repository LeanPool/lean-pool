/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Compare.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs

/-! # Signature of the aliasing theory -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.BSD.RADCOM.Log Filter

variable {W V : Coh} [W.Core] [V.Core]

/-- Trimming before strictification. -/
structure Strong.WeakTrim (F : W.Strong V) : Prop where
  ess {B} : V.Bundle B → ∃ A f, W.Bundle A ∧ (f :ₒ F.c.ob A ⟶ B) ∧ f.Iso
  liftCut {A X} : W.Bundle A → V.Visible (F.c.ob A) X →
    ∃ Y, Y ≤ (W.η.ob A).full ∧ F.g.cut Y = X

/-- Existence of weak trims. -/
class WeakTrimTheory : Prop where
  trim (V : Coh) [V.Core] :
    ∃ (W : Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (F : Strong W V), F.WeakTrim

/-- Witness of approximate retraction over anchors. -/
structure WeakReturn (F : W.Strong V) where
  /-- The index type of the anchors. -/
  J : Type 1
  /-- The anchors over which the approximate retraction is taken. -/
  A : W.Anchors J
  covers : A.Covers

  /-- The index type of the approximating family. -/
  I : Type 1
  /-- The filter along which the approximation holds. -/
  l : Filter I
  neBot : l.NeBot
  small {K : Type 1} [Small.{0} K] {P : I → K → Prop} :
    (∀ k, ∀ᶠ i in l, P i k) → ∀ᶠ i in l, ∀ k, P i k

  /-- The family of strong maps from `V` back to `W`. -/
  h : I → V.Strong W
  spect (i) : (h i).Spect
  /-- The arrow comparing the round trip with the anchor at each expression. -/
  iso : I → Expr J → W.C.Arr
  isIso (x) : ∀ᶠ i in l,
    (iso i x :ₒ (h i).c.ob (F.c.ob (A.bun x)) ⟶ A.bun x) ∧ (iso i x).Iso
  one : ∀ᶠ i in l, iso i 1 = 1
  plus (x y) : ∀ᶠ i in l, iso i (x ⊞ y) = iso i x ⊞ iso i y
  mul (x y) : ∀ᶠ i in l, iso i (x * y) = iso i x * iso i y
  cut {x U} : U ≤ A.top x →
    ∀ᶠ i in l, (W.η.arr (iso i x)).map ((h i).g.cut (F.g.cut U)) = U

/-- Hypothesis class: weak trim theory implies trim theory, and weak returns of strong maps imply
returns. -/
class AliasTheory : Prop where
  trims : WeakTrimTheory → TrimTheory
  returns {W V : Coh} [W.Core] [V.Core] [W.Dense] [W.Trimmed] [V.Dense] [V.Trimmed]
      (F : W.Strong V) :
    WeakReturn F → Returns F

end OAI.NumberTheory.BSD.RADCOM.Coh
