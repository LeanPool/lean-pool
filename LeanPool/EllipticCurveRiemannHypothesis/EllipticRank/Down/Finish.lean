/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Activate
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Result
public import LeanPool.EllipticCurveModularity.RankCircuits.Arithmetic
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Passage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Producer
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Test
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Endgame.Close
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.VF.Close
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Solver
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Breeze.Coupons
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Passage.Consequences

namespace OAI.NumberTheory.EllipticRank.Down
open OAI.NumberTheory.RankCircuits

public theorem finish (hp : PNT.Effective) (setup : Desk.Arranges)
    (activate : → → Activate) : Arithmetic := by
  have := SQ.soundness
  have := SQ.tight
  have := SQ.passagePlus
  have := SQ.Eng.engine
  have := SQ.vfSweep
  have := VF.Forge.solver
  exact arithmetic hp setup activate MW.Breeze.coupons

end OAI.NumberTheory.EllipticRank.Down
