/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Game.Jitter

/-! # Lanes -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits
open NSA Igneous Growth

instance : Testable (HFin pencilWidthN) := by
  rw [testable_iff_card,hcard_hFin]
  trop

end OAI.NumberTheory.RankCircuits
