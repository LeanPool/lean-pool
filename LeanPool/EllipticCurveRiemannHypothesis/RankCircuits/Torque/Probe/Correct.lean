/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Port

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Gauges
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Fly

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

variable (z : Station)

abbrev prismY (s : Slot) (p : HPrime) :=
  (z.changeY s p .canon .sep).range

lemma fliesBSep {p : HPrime} {A : z.branch} (ha : z.OkLocal (z.atPrime p A)) (s) :
    z.FliesB s p .sep .sep A :=
  z.flies_sep ha le_rfl le_rfl le_rfl _
