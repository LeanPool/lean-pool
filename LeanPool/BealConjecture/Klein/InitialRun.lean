/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.InitialScan
import LeanPool.BealConjecture.Tactic.InlineNat

/-! Kernel evaluation of the local checker in `Klein/InitialScan.lean`. -/


namespace OAI.NumberTheory.Beal.Klein.Initial

noncomputable def fast : Config → Bool :=
  inline_nat [Config.survey, vectors, Config.relevant, tensor] Config.check

theorem same : fast = Config.check := by inline_nat_rfl

public theorem checked : Checked := by
  unfold Checked
  rw [← same]
  decide +kernel

end OAI.NumberTheory.Beal.Klein.Initial
