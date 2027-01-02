/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Giant

/-! # The height scale -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA Growth ScaleSeq

/-- The scale built from the cloud `Cloud 649999990`. -/
@[trop_unfold] abbrev heightS : Scale :=
  Scale.of (Cloud 649999990) (Cloud_below (by decide))

end OAI.NumberTheory.RankCircuits.Igneous
