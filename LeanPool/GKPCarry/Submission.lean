/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GKPCarry.DensityOne
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_tendsto_gkpSuccessProportion_one :
    Filter.Tendsto GKPCarry.gkpSuccessProportion Filter.atTop (nhds 1) :=
  _root_.GKPCarry.tendsto_gkpSuccessProportion_one
