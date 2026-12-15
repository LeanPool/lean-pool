/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PolylogIntegrals.Proofs.A016
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_A016 :
    ∫ (x : ℝ) in 0..1, LeanPolyLog.Lir 3 x / (x * √(1 - x ^ 2)) =
      LeanPolyLog.Lir 4 (1 / 2) / 2 + 41 * Real.pi ^ 4 / 5760 + Real.log 2 ^ 4 / 48 +
        Real.pi ^ 2 * Real.log 2 ^ 2 / 6 :=
  _root_.LeanPolyLog.Proofs.A016
