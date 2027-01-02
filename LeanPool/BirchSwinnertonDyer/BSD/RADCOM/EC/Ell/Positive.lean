/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Space
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Ample

/-! # Positivity of multiples of theta -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG

/-- Every positive multiple of the theta line is acyclic and has good base change. -/
class ThetaPositive : Prop where
  positive (E : Curve) (A : Type) [CommRing A] (n : ℕ) (hn : 0 < n) :
    (n • E.theta A).Acyclic ∧ (n • E.theta A).GoodBaseChange

variable (E : Curve) (A : Type) [CommRing A]

end OAI.NumberTheory.BSD.RADCOM.Curve
