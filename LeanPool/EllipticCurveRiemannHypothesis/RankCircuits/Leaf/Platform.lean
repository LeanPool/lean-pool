/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Size

/-! # The trivial platform -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open NSA Growth ScaleSeq Igneous Ramp

/-- The one-point internal type, independent of the environment. -/
abbrev EPR (_ : EC.Env) := fixed Unit

instance : Nonempty (fixed Unit) := ⟨std ()⟩

instance : Testable (fixed Unit) :=
  ⟨by standardize; infer_instance,0,by standardize; simp⟩

end OAI.NumberTheory.RankCircuits.Leaf
