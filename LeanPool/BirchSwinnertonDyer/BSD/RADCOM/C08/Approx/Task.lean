/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Approx.Spec
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Assembly interfaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

/-- Task interface: every sufficiently structured sheet with objects of all positive ranks satisfies
`ApproxSplit`. -/
class SplitTask : Prop where
  split (C : Sheet) [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.Ranked] [C.ProductLength]
    (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r) :
    ApproxSplit C

/-- Task interface: such a sheet with a map from the rationals to endomorphisms of the unit
satisfies `ApproxComm`. -/
class CommTask : Prop where
  approx (C : Sheet) [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.Ranked] [C.ProductLength]
    (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r) (h : ℚ →+* (1 : C.Ob).End) :
    ApproxComm C

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
