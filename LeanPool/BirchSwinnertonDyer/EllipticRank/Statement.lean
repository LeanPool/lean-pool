/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Statement of the elliptic curve rank results -/

/- This statement uses Mathlib’s Weierstrass curves and `analyticOrderAt`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EllipticRank

variable (E : WeierstrassCurve ℚ)

/-- Rank of E(ℚ): we use directly Mathlib's group `E.toAffine.Point` (including
the point at infinity), as a ℤ-module. -/
def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

/-- Euler factor: evaluate Mathlib's local polynomial at p^(−s), then invert.

`WeierstrassCurve.localPolynomial` uses a minimal model over ℤₚ after
base change to ℚₚ. At good reduction the polynomial is
1 − aₚX + pX², with aₚ = p + 1 − the point count over the residue field.
At bad reduction it is respectively 1 − X (split multiplicative),
1 + X (nonsplit multiplicative) or 1 (additive). -/
def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- L is the Hasse–Weil L-function, characterized as the entire
continuation of the actual Euler product. -/
def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

/-- **Upper**. -/
def Upper : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)

end OAI.NumberTheory.EllipticRank
