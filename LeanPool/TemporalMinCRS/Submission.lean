/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.TemporalMinCRS.Results
meta import LeanPoolLinters.Challenge

/-! # Simple optimal solutions for temporal connectivity requirements -/

challenge_pair

open TemporalMinCRS

public theorem problem_exists_simple_reachability_domination :
    ∀ (n : ℕ) (G : Finset (TemporalEdge n)), IsTemporalGraph G →
      ∃ G' : Finset (TemporalEdge n),
        IsTemporalGraph G' ∧ IsSimple G' ∧ G'.card ≤ G.card ∧
          ∀ u v : Fin n, u ≠ v → Reaches G u v → Reaches G' u v :=
  TemporalMinCRS.exists_simple_reachability_domination

public theorem problem_exists_simple_optimal_solution :
    ∀ (n : ℕ) (R : Fin n → Fin n → Prop),
      ∃ G : Finset (TemporalEdge n), IsOptimalSolution G R ∧ IsSimple G :=
  TemporalMinCRS.exists_simple_optimal_solution
