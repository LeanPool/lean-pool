/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.TemporalMinCRS.TemporalGraph
public import LeanPool.TemporalMinCRS.Simplification

/-! # Simple optimal solutions to minimum connectivity requirements -/

@[expose] public section

namespace TemporalMinCRS

/-- Every temporal graph has a simple replacement with at most as many temporal
edges and containing its strict reachability relation between distinct vertices. -/
theorem exists_simple_reachability_domination : ReachDominationForm :=
  reach_domination_of_call_list_simplify call_list_simplify

/-- Every instance of MinCRS admits a simple optimal solution. -/
theorem exists_simple_optimal_solution : SimpleOptimalSolutionConjecture :=
  simple_optimal_solution_of_reach_domination exists_simple_reachability_domination

end TemporalMinCRS

end
