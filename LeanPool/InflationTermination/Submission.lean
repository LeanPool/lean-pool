/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.InflationTermination.PalomarSolutions.TriangleInflationClassification
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_classification_NW :
    ∀ (Γ : TriangleInflation.Graph.PairGraph),
      ((∃ (t : ℕ),
            1 ≤ t ∧
              ∀ (P : TriangleInflation.Graph.GTarget Γ),
                TriangleInflation.IsLaw P →
                  (TriangleInflation.Graph.GNWFeasible Γ t P ↔
                    TriangleInflation.Graph.GCompatible Γ P)) ↔
          TriangleInflation.Graph.IsDoubleStarForest Γ.G) ∧
        (TriangleInflation.Graph.IsDoubleStarForest Γ.G →
          ∀ (P : TriangleInflation.Graph.GTarget Γ),
            TriangleInflation.IsLaw P →
              (TriangleInflation.Graph.GNWFeasible Γ 2 P ↔
                TriangleInflation.Graph.GCompatible Γ P)) :=
  _root_.TriangleInflation.Graph.classification_NW
