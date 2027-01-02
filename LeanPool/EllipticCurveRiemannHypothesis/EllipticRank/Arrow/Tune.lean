/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Solo
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Genre

/-! # Tunes of chimes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow

open HX Obj
attribute [local implicit_reducible] Knobs.prod FQ.Input.pairShape

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

/-- The genre of the pad wire, namely `z.input.Genre z.padWire`. -/
@[internal] abbrev Tune := z.input.Genre z.padWire

/-- Price echo at a world: report entropy ≤ four capacities plus
target rate there plus `e`. -/
@[internal] def Echo (w : Oracle.Worlds) (l : z.Tune) (x y : z.Mark)
    (a b c d : z.Table) (e : ℝˢ) :=
  ℙᵖ(l.Echo (P.db w) e x y (.gate a) (.gate b) (.gate c) (.gate d))

/-- The tune `z.input.tune L` of the chime `L`. -/
@[internal] abbrev tune (L : Chime (z.hall m)) : z.Tune := z.input.tune L

/-- The choir `z.input.choir z.padWire` of the pad wire. -/
abbrev choir := z.input.choir z.padWire

/-- The chord `z.input.chord l` of the tune `l`. -/
@[internal] abbrev chord (l : z.Tune) := z.input.chord l

theorem tune_chord (L : Chime (z.hall m)) :
    L.matrix = z.chord (z.tune m L) := z.input.tune_chord L

end OAI.NumberTheory.EllipticRank.Casting.Performance
