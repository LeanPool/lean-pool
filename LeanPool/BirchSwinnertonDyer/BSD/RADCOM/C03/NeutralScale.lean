/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FullScale

/-! # Scaling on neutral objects -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

/-- Neutral bundles of all nonnegative ranks. -/
public instance (W : Coh) [W.Scaled] : W.N.FullScale where
  has_scale r hr := by
    rcases hr.eq_or_lt with h|h
    · exact ⟨0, (by simp [← h])⟩
    obtain ⟨A,-,-,ha,-,e,-⟩ := Scaled.exists_scale (W := W) r h
    refine ⟨A.narrow ha, ?_⟩
    rw [← r_widen, Ob.widen_narrow]
    exact e

end OAI.NumberTheory.BSD.RADCOM.Coh
