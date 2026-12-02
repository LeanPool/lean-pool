/-
Copyright (c) 2026 The Formal Conjectures Authors, Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Eonwoo Yoo
-/

-- Pinned Solution.lean credits the Formal Conjectures Authors for the statement and
-- Eonwoo Yoo for modifications. Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.FiniteGeneration

/-!
# The Evens–Venkov finite-generation theorem

Source: doi:10.1090/S0002-9947-1961-0137742-1, url:https://github.com/yooeonwoo/evens-venkov-lean/tree/66e90da94a6b07c72b3741b8aa45448816694ddb
Authors: Eonwoo Yoo
Status: verified
Main declarations: `HopfAlgebraCohomology.cohomologyRing_finiteType_monoidAlgebra`,
  `OMA.EV.groupEvenCentral`, `OMA.EV.fixedCosetFactors`
Tags: group-cohomology, finite-groups, homological-algebra
MSC: 20J06, 18G15, 16E40
-/

public section

universe u

/-- The Evens–Venkov theorem for the group algebra over an arbitrary field. -/
theorem HopfAlgebraCohomology.cohomologyRing_finiteType_monoidAlgebra
    (k : Type u) [Field k] (G : Type u) [Group G] [Finite G] :
    Algebra.FiniteType k (Bialgebra.cohomologyRing k (MonoidAlgebra k G)) :=
  EvensVenkov.evens_venkov_proved k G
