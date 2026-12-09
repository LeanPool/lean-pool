/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NandakumarRamanaRao.HumanVerification.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_equalAreaEqualPerimeterPartition :
    ∀ (F : HumanVerification.ConvexFigure) (n : ℕ),
      0 < n →
        ∃ (pieces : Fin n → HumanVerification.ConvexFigure),
          HumanVerification.IsConvexPartition F pieces ∧
            (∀ (i j : Fin n), (pieces i).area = (pieces j).area) ∧
              ∀ (i j : Fin n), (pieces i).perimeter = (pieces j).perimeter :=
  _root_.HumanVerification.equalAreaEqualPerimeterPartition
