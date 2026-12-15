/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EvensVenkov
public import LeanPool.EvensVenkov.FiniteGeneration
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_cohomologyRing_finiteType_monoidAlgebra.{u} :
    ∀ (k : Type u) [Field k] (G : Type u) [Group G] [Finite G],
      Algebra.FiniteType k (Bialgebra.cohomologyRing k (MonoidAlgebra k G)) :=
  _root_.HopfAlgebraCohomology.cohomologyRing_finiteType_monoidAlgebra

public theorem problem_groupEvenCentral.{u} :
    ∀ (k : Type u) [Field k] (G : Type u) [Group G], OMA.EV.GroupEvenCentral k G :=
  _root_.OMA.EV.groupEvenCentral

public theorem problem_fixedCosetFactors.{u} :
    ∀ (k : Type u) [Field k] {G : Type u} [Group G] [Finite G] (H : Subgroup G),
      OMA.EV.FixedCosetFactors k H :=
  _root_.OMA.EV.fixedCosetFactors
