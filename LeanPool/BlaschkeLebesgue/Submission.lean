/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/
module

public import LeanPool.BlaschkeLebesgue.Final
meta import LeanPoolLinters.Challenge

/-! # Constant-width volume bound -/

challenge_pair

public theorem problem_constantWidth_volume_gt :
    ∀ (K : ConvexBody BlaschkeLebesgue.Space),
      (interior (K : Set BlaschkeLebesgue.Space)).Nonempty →
      ∀ w : ℝ, 0 < w → BlaschkeLebesgue.HasConstantWidth K w →
        (259 / 625 : ℝ) * w ^ 3 < BlaschkeLebesgue.bodyVolume K :=
  _root_.BlaschkeLebesgue.constantWidth_volume_gt
