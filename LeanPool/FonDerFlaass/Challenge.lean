/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Fdf FonDerFlaassV2

public theorem problem_exact_bound :
    ∀ (N : ℕ) (G : Fin N → Fin N → Prop), oriented G → clean G →
      2 * (FDF N G).card ≤ fdfExactBound2 N :=
  sorry

public theorem problem_attainment :
    ∀ N : ℕ, ∃ G : Fin N → Fin N → Prop, oriented G ∧ clean G ∧
      (complement N G).card = turan34ExactLowerBound N :=
  sorry

open Finset in
public theorem problem_balanced_representation :
    ∀ {N : ℕ}, 7 ≤ N → ∀ G : Fin N → Fin N → Prop, oriented G → clean G →
      coordFlat G univ → 2 * (FDF N G).card = fdfExactBound2 N →
      ∃ (H : Fin N → Fin N → Prop) (partition : Fin N → Fin 3),
        ReachableInAtMostTwoTransfers G H ∧ oriented H ∧ clean H ∧
          Balanced partition ∧ Tripartite H partition ∧ FDF N H = FDF N G :=
  sorry
