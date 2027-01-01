/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Port
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Permit

/-! # Integrality of power matrices at other primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA

variable (z : Station) {p q : HPrime}

open scoped Classical in
theorem integralAt_powMat_other (hne : p ≠ q) (e) :
    z.k.IntegralAt q (z.powMat p e) := by
  standardize with hne
  have h : ‖(p.val : Cp q)‖ = 1 :=
    cp_norm_nat_unit.mpr <| fun hd => Ne.symm hne (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hd))
  intro v i j
  by_cases hi : i = j
  · simp [hi,h]
  · simp [hi]

end OAI.NumberTheory.RankCircuits.Square.Station
