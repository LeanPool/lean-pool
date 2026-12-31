/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.GRep

/-! # Existence of a mild quadratic twist -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North Filter
open scoped Matrix

/-- Existence of a quadratic twist of a global integral representation
satisfying our mildness convention everywhere away from p. -/
class Twist : Prop where
  find {p : Nat.Primes} (hp : 3 ≤ p.val) (V : GRep p) (hu : ∀ᶠ q in cofinite, V.Ur q) :
    ∃ (W : GRep p) (d : ℚ), d ≠ 0 ∧ W.Mild ∧ (V.Adequate → W.Adequate) ∧
      ∀ z : QB, z ^ 2 = d → ∀ g : GQ,
        (g z = z → W.rho g = V.rho g) ∧
        (g z = -z → W.rho g = -V.rho g)

end OAI.NumberTheory.RankCircuits.XL.Gal
