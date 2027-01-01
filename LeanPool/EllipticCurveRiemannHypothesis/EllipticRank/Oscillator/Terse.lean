/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Brief.Def
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.ScaleSeq

/-! # Terse elements and thin arrows -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Igneous
noncomputable section
open NSA ScaleSeq

/-- Description budget for menus of packet recodings. -/
def terseBudget : Budget := ⟨0, QS 30000⟩

/-- The element `x` is brief with respect to `terseBudget`. -/
abbrev Terse {I : Obj} (x : I) := Brief terseBudget x

/-- The internal map `f` is a brief arrow for `terseBudget`. -/
abbrev ThinArrow {I J : Obj} (f : I ⟶ᵢ J) := BriefArrow terseBudget f

end
end OAI.NumberTheory.RankCircuits.Igneous
