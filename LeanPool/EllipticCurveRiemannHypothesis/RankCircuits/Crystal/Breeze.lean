/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Seal
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Forecast
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Occlusion

/-! # Growth and Frobenius on grids -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA

open Square Crystal Deck

variable {E : EC.Env}

/-- Actual whole-grid Frobenius at a place. -/
@[internal] def frob (i : Iris E) : GridM E ⟶ᵢ GridM E :=
  ★[J := job E](Forecast.strain J i)

/-- Dual (for test primes). -/
@[internal] def bud (i : Iris E) : GridM E ⟶ᵢ GridM E :=
  ★[J := job E](Forecast.bud J i)

/-- Ore order parameters, depend on prime only. -/
@[internal] def gust (E : EC.Env) (p : HPrime) : FlareUp :=
  ★(Forecast.gust E p)

/-- The internal version of `Forecast.grow`, mapping the grid to itself. -/
@[internal] def grow (i : Iris E) (α : Ore (gust E i.p)) : GridM E ⟶ᵢ GridM E :=
  ★[J := job E](Forecast.grow J i α)

variable (i : Iris E)

@[scoped trop_trigger primePower] lemma gust_q (E p) :
    primePower (gust E p) = p.num := by standardize; rfl

lemma grow_gen (x) : grow i (gen _) x = frob i x := by standardize; exact Forecast.grow_gen ..

lemma grow_star_gen (x) : grow i (star (gen _)) x = bud i x := by standardize; rfl

lemma frob_bijective : Function.Bijective (frob i) := by
  constructor
  · intro x y h; standardize with h; exact (Forecast.strain _ i).injective h
  · intro y; standardize; exact (Forecast.strain _ i).surjective y

end OAI.NumberTheory.RankCircuits.Igneous
