/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BlockSpectralSensitivity.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_bs_gt_lam_rpow :
    ∃ (f :
      BSLambda.Input (BSLambda.Construction.Coord BSLambda.Final.Idx BSLambda.Final.r) →
        Bool),
      BSLambda.lam f ^ (2.12 : ℝ) < (↑(BSLambda.bs f) : ℝ) :=
  _root_.BSLambda.Final.exists_bs_gt_lam_rpow
