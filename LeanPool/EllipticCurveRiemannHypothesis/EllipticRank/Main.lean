/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.Arithmetic

import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Production
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Desk.Premium
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Finish
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Completion

/-! # The main theorem of the elliptic rank development -/

namespace OAI.NumberTheory.EllipticRank
open OAI.NumberTheory.RankCircuits

public theorem arithmetic : Arithmetic := by
  obtain ⟨hp,setup⟩ := production Desk.luxury
  exact Down.finish hp setup Down.activate

end OAI.NumberTheory.EllipticRank
