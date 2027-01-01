/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Obs

/-! # Tunings and spanning values -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

/-- Timeline, change of scale, and monetary unit for Portal. -/
structure Tune (G L : Scale) where
  le : L ≤ G
  /-- The positive monetary unit of the tuning, in `G.R`. -/
  unit : G.R
  pos : 0 < unit
  /-- The positive total of the tuning, an element of `G.R`. -/
  total : G.R
  total_pos : 0 < total
  /-- The index type of the tuning, small for the scale `G`. -/
  idx : NSA.Obj.{0}
  [small : G.Small idx]

attribute [instance] Tune.small
attribute [trop_trigger Tune.unit] Tune.pos

variable {G L : Scale}

namespace Tune

variable (t : Tune G L)

/-- The observer at the high scale determined by the tuning's low scale and total. -/
abbrev obs : Obs G := ⟨L, t.le, t.total, t.total_pos⟩

/-- The quotient `x / t.unit` is approximately equal to `y` at the low scale. -/
def Span (x : G.R) (y : L.R) : Prop :=
  (x / t.unit).val =ₐ[L.v] y.val

/-- No change of unit. -/
def Fix (_t : Tune G L) (x : G.R) (y : L.R) : Prop :=
  x.val =ₐ[L.v] y.val

theorem zero : t.Span 0 0 := by unfold Span; rtrop

variable {t} {x x' : G.R} {y y' : L.R}

theorem Span.add (h : t.Span x y) (k : t.Span x' y') :
    t.Span (x+x') (y+y') := by
  unfold Span at *
  rw [add_div]
  have : G.Mod L.v := t.le
  rtrop

theorem Span.sub (h : t.Span x y) (k : t.Span x' y') :
    t.Span (x-x') (y-y') := by
  unfold Span at *
  rw [sub_div]
  have : G.Mod L.v := t.le
  rtrop

end Tune

end OAI.NumberTheory.EllipticRank.Low
