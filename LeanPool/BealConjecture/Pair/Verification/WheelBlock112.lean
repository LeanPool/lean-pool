/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Pair.Verification.WheelInput

/-! # Wheel-sieve verification for offsets 112 through 127 -/

namespace OAI.NumberTheory.Beal.Pair.Ranges

/-- Verify the 16 wheel progressions beginning at offset 112. -/
public theorem wheelBlock112 : Split wheelTest 4 112 := by
  repeat' apply And.intro
  all_goals change _ = true; decide +kernel

end OAI.NumberTheory.Beal.Pair.Ranges
