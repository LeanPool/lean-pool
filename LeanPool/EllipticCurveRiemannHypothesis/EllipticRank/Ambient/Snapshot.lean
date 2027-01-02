/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Scenery
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Budget

/-! # Snapshots of sceneries -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA

/-- The stage data of the scenery `s`, collecting its field, kit, `K0`, `n`, `bar`, `L`, primes and
`q`. -/
@[implicit_reducible] def snapshot (s : Hy Scenery) : StageData where
  k := ★(s.toStationField)
  kit := ★(s.kit)
  K0 := ★(s.K0)
  n := ★(s.dial.n)
  bar := ★(s.bar)
  L := ★(s.L)
  primes := ★(s.primes)
  q := ★(s.q)
  fin := by standardize; exact s.finite
  nonempty := by standardize; exact s.nonempty

end OAI.NumberTheory.EllipticRank.Casting
