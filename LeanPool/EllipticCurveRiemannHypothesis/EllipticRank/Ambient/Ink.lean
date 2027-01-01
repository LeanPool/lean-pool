/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Production

/-! # Frames and ink of a scenery -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits

open Spectrum

/-- The frame `Wind.frame s.chart` of the chart of the scenery `s`. -/
abbrev Scenery.wf (s : Scenery) := Wind.frame s.chart

/-- The book on the theater clock whose label predicate says the frame of the label equals `s.wf`.
-/
def Scenery.ink (s : Scenery) : FQ.Book s.theater.clock :=
  fun _ l => WLabel.F l = s.wf

/-- Book covers every cell at our chart. -/
def Production.Inked (s : Production) :=
  ∀ v l, s.ink v l → s.book v l

end OAI.NumberTheory.EllipticRank.Casting
