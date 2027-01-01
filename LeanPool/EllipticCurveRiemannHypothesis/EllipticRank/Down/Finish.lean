/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Activate
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Result
public import LeanPool.EllipticCurveModularity.RankCircuits.Arithmetic
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Test
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Coupons

/-! # Finishing -/

namespace OAI.NumberTheory.EllipticRank.Down
open OAI.NumberTheory.RankCircuits

public theorem finish (hp : PNT.Effective) (setup : Desk.Arranges)
    (activate : Activate) : Arithmetic :=
  arithmetic hp setup activate MW.Breeze.coupons

end OAI.NumberTheory.EllipticRank.Down
