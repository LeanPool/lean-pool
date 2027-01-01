/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.TopSite.Local
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Topos.Diagram
public import Mathlib.Topology.Category.TopCat.Basic

/-! # Diagrams over points of a topological site -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence


/-- The site of opens as a diagram indexed by spaces. -/
abbrev topSites : Sites TopCat.{0} where
  obj X := TopSite X
  map f := TopSite.map f.hom
  map_id _ := TopSite.map_id
  map_comp _ _ := TopSite.map_comp _ _

end OAI.NumberTheory.Transcendence
