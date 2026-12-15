/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.Venue.Solution
public import LeanPool.C149.Venue.SolutionAlgebraic
public import LeanPool.C149.Venue.SolutionAllocation
public import LeanPool.C149.Venue.SolutionEnvelope
public import LeanPool.C149.Venue.SolutionOptimizer
public import LeanPool.C149.Venue.SolutionQubit

/-!
# Unequal-noise information profiles with a prescribed quantum helper spectrum

Source: url:https://github.com/VanGogh7777/c149-lean/tree/795421d288250accb0e9cb981c9688e731d7b2f6
Authors: Mark Gladden
Status: verified
Main declarations: `C149.GeneralPhysicalProfileLimit.four_physical_profiles_tendsto_palomar`,
  `C149Pilot.Qubit.profile_eq_sixBranchValue`, `C149Pilot.Envelope.contact_unique`,
  `C149Pilot.Allocation.repeated_profile_eq_allocationValue`,
  `C149Pilot.Optimizer.exists_simultaneous_optimizer_and_dual`,
  `C149Pilot.Algebraic.graph_isRationalSemialgebraic`
Tags: quantum-information, matrix-analysis, semialgebraic-geometry
MSC: 81P47, 81P17
-/
