/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GapCVP.Part18
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_gapCVP400IsNPHard :
    GapCVP.Comparator.IsNPHardPromise GapCVP.Comparator.gapCVP400Promise = Bool.true :=
  _root_.GapCVP.Comparator.gapCVP400IsNPHard
