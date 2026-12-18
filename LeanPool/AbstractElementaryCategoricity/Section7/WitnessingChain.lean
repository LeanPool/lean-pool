/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section6.FreeExtension

/-! # Witnessing chain -/

@[expose] public section

namespace AEC
section

universe u

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}

/-- **Definition 7.10.** A witnessing chain for marks `bᵢ` has `bᵢ` in the successor of stage
`i`, with `tp(bᵢ/Mᵢ)` the free lift of `tp(bᵢ/A)`. -/
structure WitnessingChain (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (A : W.Object μ hμ) where
  /-- The index type of the stages of the witnessing chain. -/
  δ : Type u
  /-- The object at each stage of the chain. -/
  obj : δ → W.Object μ hμ
  /-- The arrow from the fixed base into a stage. -/
  into : (i : δ) → SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ (obj i))
  into_arrow : ∀ i, W.permitted (X := A) (Y := obj i) (into i)
  /-- The stage at which the current row receives its witnesses. -/
  next : δ → δ
  /-- The transition arrow from a stage to its successor used for witnessing. -/
  step : (i : δ) →
    SystemArrow K S (W.asSystem hμ (obj i)) (W.asSystem hμ (obj (next i)))
  step_arrow : ∀ i, W.permitted (X := obj i) (Y := obj (next i)) (step i)
  /-- The coordinate type of the witnesses associated to each stage. -/
  markIdx : δ → Type u
  /-- The marked occurrences in the next stage that provide the witnesses. -/
  mark : (i : δ) → markIdx i → Occurrence K S (W.asSystem hμ (obj (next i)))
  finite_mark : ∀ i, Finite (markIdx i)
  free : ∀ i, IsFreeFrom (into i) (into_arrow i)
    (asTuple (step i) (step_arrow i) (mark i))

/-- The chain is an all-dominated-increment chain when each successor is all-dominated over
the preceding stage plus the new mark. -/
def AllDominatedIncrement (C : WitnessingChain W hμ A) : Prop :=
  ∀ i, AllDominated (C.step i) (C.step_arrow i) (C.markIdx i) (C.mark i)

end
end AEC
