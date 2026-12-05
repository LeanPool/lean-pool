/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.PitchScale

/-! The arc twist uses a band in the X cylinder cuff momentum. -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ArcTorus

/-- Plateau of restored join cuffs. -/
def plateau (S R : ℝ) : Set ℝ :=
  Set.Icc (ToricCorner.thin R (0.3 * S)) (ToricCorner.thin R (0.2 * S))

/-- Restoration supported in this interval. -/
def activeInterval (S R : ℝ) : Set ℝ :=
  Set.Icc (ToricCorner.thin R (0.45 * S)) (ToricCorner.thin R (0.125 * S))

end Yamabe.Surgery.ArcTorus

end

end

end ExoticFourSphere
