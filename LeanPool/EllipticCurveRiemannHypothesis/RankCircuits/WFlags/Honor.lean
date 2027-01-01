/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Plus
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.PassagePlus

/-! # Honor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ
open Square

instance passagePlus : PassagePlus where
  le := Setup.Sail.plus_le
  ge := Setup.Sail.plus_ge

end OAI.NumberTheory.RankCircuits.SQ
