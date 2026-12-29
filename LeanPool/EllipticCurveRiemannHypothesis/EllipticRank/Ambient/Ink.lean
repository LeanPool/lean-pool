/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Production

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits

open Spectrum

abbrev Scenery.wf (s : Scenery) := Wind.frame s.chart

def Scenery.ink (s : Scenery) : FQ.Book s.theater.clock :=
  fun _ l => WLabel.F l = s.wf

/-- Book covers every cell at our chart. -/
def Production.Inked (s : Production) :=
  ∀ v l, s.ink v l → s.book v l

end OAI.NumberTheory.EllipticRank.Casting
