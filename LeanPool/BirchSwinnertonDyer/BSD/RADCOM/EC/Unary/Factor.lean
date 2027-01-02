/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Points

/-! Splitting of the pullback of a point by multiplication. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open AG CategoryTheory

/-- Hypothesis class: the pullback of `thetaAt a` under `[n]` splits as the sum over preimages of
`a`, via a unit section. -/
class UnaryFactor : Prop where
  factor {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
    {n : ℤ} (hn : (n : F) ≠ 0) (a : E.Point F)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Function.Injective x)
    (hx : ∀ y, y ∈ Set.range x ↔ n • y = a) :
    ∃ u ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _) - ∑ i, E.thetaAt (x i).toProj).sects,
      IsUnit u ∧
      (n • 𝟙 (E.X F)).comap (E.zAt a.toProj) = u * ∏ i, E.zAt (x i).toProj

end OAI.NumberTheory.BSD.RADCOM
