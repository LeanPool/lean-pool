/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.WindowPrice.ProtocolBounds
public import LeanPool.BealConjecture.Bose.Existence
public import LeanPool.BealConjecture.Degree.Penalty
public import LeanPool.BealConjecture.Profile.Existence
public import LeanPool.BealConjecture.Cone.Costs
public import LeanPool.BealConjecture.WindowProtocol.Main
import LeanPool.BealConjecture.Gauss.Zoom
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Padic

/-! # Existence in the Window Price development -/

namespace OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith

public theorem from_inputs
    (g : Gauss.Existence) (h : SensorFormula)
    (K : Type) [Field K] [NumberField K] :
    Nonempty (System K) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S, hs⟩ := g (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  let v : PPlace K 2 := Classical.ofNonempty
  exact exists_system_of_sheet Z v.val (Z.sheet hs h)

end OAI.NumberTheory.Beal.WindowPrice
