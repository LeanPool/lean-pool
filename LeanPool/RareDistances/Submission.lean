/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Erdos132
meta import LeanPoolLinters.Challenge

/-!
# Rare distances in the Euclidean plane
-/

challenge_pair

public theorem problem_tendsto_minLowMultiplicityDistances :
    Filter.Tendsto RareDistances.FC.minLowMultiplicityDistances
      Filter.atTop Filter.atTop :=
  _root_.RareDistances.FC.tendsto_minLowMultiplicityDistances

public theorem problem_rare_distances_unbounded :
    ∀ K : ℕ, ∃ n₀ : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      n₀ ≤ P.card → K < (RareDistances.FC.lowMultiplicityDistances P).ncard :=
  _root_.RareDistances.FC.rare_distances_unbounded

public theorem problem_two_rare_distances_eventually :
    ∃ n₀ : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      n₀ ≤ P.card → 2 ≤ (RareDistances.FC.lowMultiplicityDistances P).ncard :=
  _root_.RareDistances.FC.two_rare_distances_eventually
