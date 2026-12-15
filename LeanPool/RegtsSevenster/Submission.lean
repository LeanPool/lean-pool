/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RegtsSevenster.RS.Summit
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_regts_sevenster_characterisation :
    ∀ (f : RS.ClosedFragment → ℂ),
      f RS.emptyClosedFragment = 1 →
        (∀ (W₁ W₂ : RS.ClosedFragment) (_a : RS.Fragment.Equiv W₁ W₂), f W₁ = f W₂) →
          ((∃ (R : ℕ), RS.EdgeRankBounded f R) ↔ RS.IsMixedPartitionFunction f) :=
  _root_.RS.regts_sevenster_characterisation
