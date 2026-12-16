/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.EffDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.Tactic

/-! # Bundled semialgebraic maps

Wrappers `SAMap X Y`, `SAPoint X` for algorithms operating on the types
of maps/points, such as enumeration. These are math definitions with the
`SA ∅` predicate; they have representations via `esa`, `esaC`.

Binder macros similar in spirit to `OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

/-- Type with a notion of effective semialgebraicity: `eff_intro X _`. -/
scoped macro "ECODE " Xs:ident+ ", " t:term : term => do
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [SACode $X], $t)

/-- Semialgebraic object with presentation: `eff_intro X _ _ _`. -/
scoped macro "ESA " Xs:ident+ ", " t:term : term => do
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [SACoord $X] [SACode $X],
        saData $X ⟶ₑ $t)

/-- Semialgebraic space with presentation: `eff_intro X _ _ _ _`. -/
scoped macro "ESPACE " Xs:ident+ ", " t:term : term => do
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [TopologicalSpace $X] [SACoord $X] [SACode $X],
        spaceData $X ⟶ₑ $t)

/-- Map with semialgebraic description: `eff_intro f _`. When using
multiple identifiers avoid capture in the type. -/
scoped macro "SAINPUT " fs:ident+ " : " ty:term ", " t:term : term => do
  fs.foldrM (init := t) fun f t =>
    `(ALL $f:ident : $ty, esa $f ⟶ₑ $t)


noncomputable section

variable (X Y : Type) [SACoord X] [SACoord Y]

/-- Maps semialgebraic over the real algebraic numbers. -/
@[ext] structure SAMap where
  /-- The function underlying the semialgebraic map. -/
  toFun : X → Y
  sa : SA ∅ toFun

/-- Points semialgebraic over the real algebraic numbers. -/
@[ext] structure SAPoint where
  /-- The value of the semialgebraically definable point. -/
  val : X
  sa : SA.Const ∅ val

instance [SACode X] [SACode Y] : ERep (SAMap X Y) :=
  ⟨fun f => esa f.toFun⟩

instance [SACode X] : ERep (SAPoint X) :=
  ⟨fun x => esaC x.val⟩

variable {X Y}

instance : CoeFun (SAMap X Y) (fun _ => X → Y) := ⟨SAMap.toFun⟩
instance : CoeOut (SAPoint X) X := ⟨SAPoint.val⟩

attribute [sadef comp] SAMap.sa
attribute [sadef] SAPoint.sa

end
end OAI.NumberTheory.Transcendence.Effective
