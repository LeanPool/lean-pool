/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos132N14.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_erdos132_for_fourteen_of_published_inputs :
    LeanPool.Erdos132N14.PublishedAtMostSixDistanceCardinalityBound →
      LeanPool.Erdos132N14.SzollosiOstergardThirteenPointSixDistanceClassification →
        ∀ (P : LeanPool.Erdos132N14.Configuration (Fin 14)),
          LeanPool.Erdos132N14.Erdos132ForFourteen P :=
  _root_.LeanPool.Erdos132N14.erdos132_for_fourteen_of_published_inputs
