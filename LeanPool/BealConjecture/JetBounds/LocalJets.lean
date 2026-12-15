/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.JetBounds.JetLaws
public import LeanPool.BealConjecture.Profile.Existence
public import LeanPool.BealConjecture.Profile.Rules
import LeanPool.BealConjecture.Jets.PrismConstruction
import LeanPool.BealConjecture.Jets.Lower
import LeanPool.BealConjecture.JetBounds.Taper
import LeanPool.BealConjecture.JetBounds.Sweep
import LeanPool.BealConjecture.JetBounds.FlagOverlap
import LeanPool.BealConjecture.JetBounds.Cover

/-! # Local Jets in the Jet Bounds development -/

namespace OAI.NumberTheory.Beal.Jets

public theorem jets (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    JetAPI K := by
  have h := lower K (prisms K)
  exact {
    taper := fun L => taper h L
    sweep := fun L => sweep h L
    flagOverlap := flagOverlap h
    realizesProfile_frob := fun hk hu _ hw hl _ _ _ hx =>
      (realizesProfile_frob_iff h hk hu hw hl).mp hx
    feeds_frob := fun hk hu _ hw _ _ _ ha ht hl le _ _ _ hx hy =>
      feeds_frob h hk hu hw ha ht hl le hx hy
    covers := fun hk hu _ _ _ _ ht hc hl _ _ _ hx => covers h hk hu ht hc hl hx
  }

end OAI.NumberTheory.Beal.Jets
