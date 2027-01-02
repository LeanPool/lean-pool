/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Pitch
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Whistle

/-! # The rich harp instance -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

variable (z : Archive) [z.Ukulele]

/-- The Harp contract is fulfilled. -/
theorem richHarp : z.RichHarp where
  toPitchEngine := z.pitchEngine
  voucher := z.cache_erosion
  trace_leash := z.cache_leash

end OAI.NumberTheory.RankCircuits.Archive
