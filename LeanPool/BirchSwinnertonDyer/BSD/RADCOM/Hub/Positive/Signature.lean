/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # Positive languages, theories and saturation -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Positive
open Cardinal Set
universe u

/-- Atom syntax; atoms transport covariantly and are finitely supported. -/
structure Language where
  /-- The type of atoms over each set of names. -/
  Atom : Type u → Type u
  /-- The renaming of atoms along a map of names. -/
  map {X Y : Type u} : (X → Y) → Atom X → Atom Y
  map_id {X : _} (a : Atom X) : map id a = a
  map_comp {X Y Z} (g : Y → Z) (f : X → Y) (a : Atom X) :
    map (g ∘ f) a = map g (map f a)
  finitary {X : _} (a : Atom X) :
    ∃ s : Set X, s.Finite ∧
      ∀ {Y : _} (f g : X → Y), EqOn f g s → map f a = map g a

/-- A set of atoms of the language `L` over the variables `X`. -/
abbrev Language.Diagram (L : Language) (X) := Set (L.Atom X)

variable {L : Language.{u}} {X Y : Type u}

/-- Contravariant, compact consistency. -/
structure Theory (L : Language) where
  /-- The predicate saying which diagrams are consistent. -/
  Consistent {X : _} : L.Diagram X → Prop
  maps {X Y : _} (f : X → Y) {D E} :
    MapsTo (L.map f) D E → Consistent E → Consistent D
  compact {X : _} {D : L.Diagram X} :
    (∀ A ⊆ D, A.Finite → Consistent A) → Consistent D

/-- Positive saturation. Given a request R on up to #X names (including
parameters on a set p of size ≤ μ assigned via g), if D and R can be
mapped into a common consistent diagram respecting the pins, then R
itself can be mapped into D respecting the pins. -/
structure Theory.Saturated (T : Theory L) (D : L.Diagram X) (μ : Cardinal.{u}) : Prop where
  consistent : T.Consistent D
  infinite : ℵ₀ ≤ #X
  big : μ ≤ #X
  power : #X ^ μ ≤ #X
  realize {Y : _} (R : L.Diagram Y) (p : Set Y) (g : Y → X) :
    #Y ≤ #X → #p ≤ μ →
    (∃ (Z : Type u) (E : L.Diagram Z) (f : X → Z) (h : Y → Z),
      T.Consistent E ∧ MapsTo (L.map f) D E ∧ MapsTo (L.map h) R E ∧
        EqOn h (f ∘ g) p) →
    ∃ h : Y → X, MapsTo (L.map h) R D ∧ EqOn h g p

/-- Hypothesis class: every consistent diagram embeds into a `μ`-saturated diagram of the theory. -/
class PositiveLemma : Prop where
  exists_sat {L : Language.{u}} (T : Theory L)
    {X : _} [Nonempty X] {D : L.Diagram X} (hd : T.Consistent D) (μ : Cardinal.{u}) :
    ∃ (Y : Type u) (E : L.Diagram Y) (f : X ↪ Y),
      T.Saturated E μ ∧ MapsTo (L.map f) D E

end OAI.NumberTheory.BSD.RADCOM.Positive
