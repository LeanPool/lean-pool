/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Theorem.AbsoluteRenormalizedDirichletWellPosed
public import LeanPool.SolaUnique.Frozen.Theorem.AbsoluteRenormalizedNeumannWellPosed
public import LeanPool.SolaUnique.Frozen.Theorem.SelectsOfSolaDirichlet
public import LeanPool.SolaUnique.Frozen.Theorem.SelectsOfVagueDirichlet
public import LeanPool.SolaUnique.Frozen.Theorem.SelectsOfWeakNeumann
public import LeanPool.SolaUnique.Frozen.WellDefined.ExistsUniqueCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.WellDefined.ExistsUniqueEnergyPairing
public import LeanPool.SolaUnique.Frozen.WellDefined.ExistsUniqueLiftEnergySolution

/-!
# SOLA are unique

Source: arxiv:2612.27173, url:https://github.com/tuomokuusi/SOLAareunique/tree/81296d06397aec326b86415e6c6f9c7bc4993fd4
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
Status: verified
Main declarations: `PLaplace.absoluteRenormalized_dirichlet_wellPosed`,
  `PLaplace.absoluteRenormalized_neumann_wellPosed`, `PLaplace.selects_of_sola_dirichlet`,
  `PLaplace.selects_of_vague_dirichlet`, `PLaplace.selects_of_weak_neumann`,
  `PLaplace.existsUnique_capacitaryDecomposition`, `PLaplace.existsUnique_energyPairing`,
  `PLaplace.existsUnique_liftEnergySolution`
Tags: nonlinear elliptic equations, renormalized solutions, Sobolev spaces, measure data, capacity
MSC: 35J62, 35R06, 35A02, 31C15
-/
