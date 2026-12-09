/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AldousLyons.MIPRE.TailoredMIP
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_aldous_lyons_false :
    ¬SubgroupTestValue.AldousLyons :=
  sorry

public theorem problem_tailored_halting_reduction :
    TailoredGameValue.TailoredHaltingReduction :=
  sorry
