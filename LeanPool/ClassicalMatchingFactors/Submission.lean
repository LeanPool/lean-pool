/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ClassicalMatchingFactors.Factors.Tutte
public import LeanPool.ClassicalMatchingFactors.Matching.Berge
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_tutte_berge.{u_1} :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V),
      ∃ (M : G.Subgraph) (U : Set V),
        M.IsMatching ∧
          2 * M.edgeSet.ncard + BergeMatching.oddCount G U = Nat.card V + U.ncard :=
  _root_.BergeMatching.exists_tutte_berge

public theorem problem_tutte_f_factor.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (f : V → ℕ),
      (∃ (H : SimpleGraph V) (_x : DecidableRel H.Adj),
          H ≤ G ∧ ∀ (v : V), H.degree v = f v) ↔
        ∀ (S T : Finset V),
          Disjoint S T →
            (↑(FFactor.oddCount G f S T) : ℤ) ≤
              HSub.hSub (α := ℤ) (∑ v ∈ S, (↑(f v) : ℤ)) (∑ v ∈ T, (↑(f v) : ℤ)) +
                ∑ v ∈ T, (↑{u ∈ G.neighborFinset v | u ∉ S}.card : ℤ) :=
  _root_.FFactor.tutte_f_factor
