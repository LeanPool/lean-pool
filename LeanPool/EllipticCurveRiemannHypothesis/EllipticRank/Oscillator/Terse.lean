/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Brief.Def
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.ScaleSeq

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Igneous
noncomputable section
open NSA ScaleSeq

/-- Description budget for menus of packet recodings. -/
def terseBudget : Budget := ⟨0, QS 30000⟩

abbrev Terse {I : Obj} (x : I) := Brief terseBudget x

abbrev ThinArrow {I J : Obj} (f : I ⟶ᵢ J) := BriefArrow terseBudget f
