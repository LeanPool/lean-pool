/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MovingSofa.Development.Geometry.Applications.Development003
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sofaConstant_eq_volume_gerversSofa :
    MovingSofa.sofaConstant =
      (MeasureTheory.MeasureSpace.volume : Set (EuclideanSpace ℝ (Fin 2)) → ENNReal)
        MovingSofa.gerversSofa :=
  _root_.MovingSofa.sofaConstant_eq_volume_gerversSofa
