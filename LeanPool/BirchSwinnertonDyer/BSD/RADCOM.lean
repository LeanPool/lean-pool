/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.Assembly
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ShortBridge
import LeanPool.BirchSwinnertonDyer.EllipticRank
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Join
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Spine.Consequences

/-! # The RADCOM part of the development -/

namespace OAI.NumberTheory.BSD.RADCOM

/-- The rank identity (on the given curve), including existence and uniqueness
of the L-function. -/
public theorem main : MainStatement :=
  Assembled.mainStatement

/-- The lower bound on the point rank. -/
public theorem lower : Lower :=
  Assembled.lower

/-- Vanishing to order at least `m` gives `m` points on that curve
independent modulo torsion. -/
public theorem independent
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : EllipticRank.IsLFunction E L)
    (m : ℕ) (hm : (m : ℕ∞) ≤ analyticOrderAt L 1) :
    ∃ P : Fin m → E.toAffine.Point,
      ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0 :=
  independent_of_short EllipticRank.upper Assembled.lowerShort E hE L hL m hm

end OAI.NumberTheory.BSD.RADCOM
