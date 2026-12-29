/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Topos.Diagram
public import LeanPool.OddZetaValues.Geo.Topos.OverMap
public import LeanPool.OddZetaValues.Deep.Et.Site

/-!
# Induced morphism of small étale sites

We write `EtSite.map f` for the geometric morphism
`etSites.map f`, induced by a scheme morphism `f`.
See `OverMap` for API.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}}

/-- The assignment of the étale site to a scheme and of the induced site map to a morphism. -/
abbrev etSites : Sites Scheme.{0} where
  obj := EtSite
  map := OverSite.map _ _
  map_id _ := OverSite.map_id ..
  map_comp := OverSite.map_comp _ _

namespace EtSite

/-- The underlying map used by `EtSite`, given by `OverSite.map _ _ f`. -/
abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f

@[simp]
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  etSites.map_id X

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map g).comp (map f) :=
  etSites.map_comp f g

@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.push f := rfl

end EtSite

lemma etSites_map (f : X ⟶ Y) : etSites.map f = EtSite.map f := rfl

end OAI.NumberTheory.Transcendence
