/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Ideal
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Por.Table
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Compasses for cabs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Square Igneous Freeze VF ScaleSeq Assembly Por

/-- Standard reward and echo primes. -/
def airspace (z : Archive) := {p : Nat.Primes | p ∉ z.E.bad}

/-- Slow tangent or arc scale. -/
@[trop_unfold] def Light (x : ℝˢ) :=
  0 < x ∧ x ≺ 1 ∧ (QS 10000).Mod x⁻¹

variable {z : Archive}

/-- A compass over a cab with an arc light, a tangent light, sharp angles away from bad primes and a
table. -/
structure Compass (F : Cab z) (ξ ε : ℝˢ) where
  arc : Light ξ
  tangent : Light ε
  sharp : ∀ p, p ∉ z.E.bad → Real.sin (z.E.θ p) ≠ 0
  /-- The table of the compass, relating the return of `F` at `y₀` to its moves. -/
  table : Por.Table (F.ret y₀) (fun s w => F.move s w y₀) ξ ε (by trop)

lemma Compass.rad {F : Cab z} {ξ ε} (R : Compass F ξ ε) : Rad ε := by trop [R.tangent]

end OAI.NumberTheory.RankCircuits.Collision
