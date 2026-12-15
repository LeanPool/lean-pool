/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MicrowaveNetworks.HybridCouplersPhaseShifters
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_implementable_dft :
    ∀ (L : ℕ),
      MiLAC.HybridCouplersPhaseShifters.Implementable (n := 2 ^ L)
        (MiLAC.HybridCouplersPhaseShifters.dft (2 ^ L)) :=
  _root_.MiLAC.HybridCouplersPhaseShifters.implementable_dft
