/-
Copyright (c) 2026 Vasily Ilin, Brian Nugent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, Brian Nugent
-/
module

public import LeanPool.GrothendieckVanishing.CohomologyConnectingMaps

/-!
# Naturality of the degree-zero identification with sections
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Abelian Limits Opposite

/-- The degree-`0` sheaf cohomology functor is naturally isomorphic to taking sections on `⊤`. -/
noncomputable def sheafH0NatIsoSections {X : TopCat.{u}} :
    sheafCohomologyFunctor X 0 ≅
      sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤) :=
  NatIso.ofComponents (fun F ↦ (sheafH0EquivSections F).toAddCommGrpIso)
    fun {F G} f ↦ by
      apply AddCommGrpCat.ext
      intro x
      exact sheafH0EquivSections_natural f x
