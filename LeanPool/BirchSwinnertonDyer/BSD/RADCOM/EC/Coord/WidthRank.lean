/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Det

/-! # Dimension on the global axes

Support restriction plus finite-dimensional Riemann-Roch.
Used for horizontal frames and literal multipliers etc.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG

/-- Finiteness for width sections even on arbitrary axes.
For positive definite standard width, dimension formula. -/
class WidthRank : Prop where
  finite (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} (c : ι → Color) (W : HMat ι) :
    Module.Finite F (E.width I c W).sects
  finrank (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} {c : ι → Color} {W : HMat ι} {s : Finset ι}
    (hW : W.Standard I.isSome c) (hs : W.On s) (hp : W.PosDefOn s) :
    (Module.finrank F (E.width I c W).sects : ℝ) = (W.restr s).det

end OAI.NumberTheory.BSD.RADCOM.Curve
