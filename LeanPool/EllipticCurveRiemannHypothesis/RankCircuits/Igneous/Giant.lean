/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Numbers
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Scale

/-!
# Working top precision
OAI.NumberTheory.EllipticRank change to Seed Spires: remove intermediary spires here,
decrease working top precision to `QS 1260000`, still far above gS.
Bigger cardinal cutoffs use `ScaleSeq.Cloud`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

/-- Working sharp precision for Activation. -/
@[trop_unfold] abbrev topS := QS 1260000

@[trop_trigger Cloud]
theorem spire_cloud (i : ℕ) :
    1 ≺ₐ[expJ 1000000] Cloud i := by
  unfold expJ Cloud
  simp only [Nat.reduceAdd]
  apply expGap <;> trop

example : topS.Tiny (1 / expJ 1000) := by trop

end OAI.NumberTheory.RankCircuits.Igneous
