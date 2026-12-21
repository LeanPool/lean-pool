/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PolynomialEdge

/-! # Rational edge comparisons before horizontal normalization -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι]

/-- Rational horizontal coordinate with a prescribed common denominator. -/
def rightVector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) : ι → ℝ :=
  fun i => rightEval d (fun j => c j i) t / b

/-- Polynomial edge data before removal of the rational horizontal part.
The right factor may vary from edge to edge, but b is common. -/
structure RawEdge (B : Bracket ι) (d b : ℕ) (vx vy : ℕ → ι → ℝ)
    (zx zy : ℕ → ℝ) (p q : ℕ) (c : ℕ → ι → ℤ) (D : ℕ → ℤ) (K m r : ℝ) where
  /-- Coordinate error polynomials in the horizontal identity. -/
  e : ι → Polynomial ℝ
  /-- Scalar error polynomial in the central identity. -/
  g : Polynomial ℝ
  edeg : ∀ i, (e i).natDegree ≤ d
  gdeg : g.natDegree ≤ d
  esmall : ∀ t : ℝ, |t - m| ≤ r → ∀ i, |(e i).eval t| ≤ K
  gsmall : ∀ t : ℝ, |t - m| ≤ r → |g.eval t| ≤ K
  horizontal : ∀ t : ℝ, vectorEval d vx (q * t) =
    (fun i => (e i).eval t) + vectorEval d vy (p * t) + rightVector d b c t
  central : ∀ t : ℝ,
    coeffEval d zx (q * t) - coeffEval d zy (p * t) = rightEval d D t / b + g.eval t +
      B.apply (fun i => (e i).eval t) (vectorEval d vy (p * t)) +
      B.apply ((fun i => (e i).eval t) + vectorEval d vy (p * t)) (rightVector d b c t)

/-- All prescribed edges have rational polynomial comparisons. -/
def Raw (B : Bracket ι) (d b : ℕ) (E : α → α → Finset (ℕ × ℕ))
    (x : α → ℝ) (v : α → ℕ → ι → ℝ) (z : α → ℕ → ℝ) (Q h K : ℝ) : Prop :=
  ∀ ⦃a l p q⦄, (p, q) ∈ E a l → ∃ c D,
    Nonempty (RawEdge B d b (v a) (v l) (z a) (z l) p q c D K (h * x a / q) (h / Q))

end Poly
end
end Chowla.Lift
