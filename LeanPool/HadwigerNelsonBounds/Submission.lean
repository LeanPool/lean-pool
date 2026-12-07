/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HadwigerNelsonBounds.PartsSpindle
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hadwiger_nelson_known_bounds :
    5 ≤ HadwigerNelsonBounds.unitDistanceGraph.chromaticNumber ∧
      HadwigerNelsonBounds.unitDistanceGraph.chromaticNumber ≤ 7 :=
  _root_.HadwigerNelsonBounds.hadwiger_nelson_known_bounds
