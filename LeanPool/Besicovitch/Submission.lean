/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Besicovitch.Main.RationalBound
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sigmaOne_plane_le_barS :
    LeanPool.Besicovitch.sigmaOne (EuclideanSpace ℝ (Fin 2)) ≤ 6934 / 10000 :=
  _root_.LeanPool.Besicovitch.sigmaOne_plane_le_barS
