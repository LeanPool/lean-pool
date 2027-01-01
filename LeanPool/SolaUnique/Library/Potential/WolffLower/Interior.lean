/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.DyadicWolffSum
public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.SupersolutionMoments
public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.NegativePowerEnergy
public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.GradientEstimate
public import LeanPool.SolaUnique.Library.Potential.WolffLower.Interior.AnnularMass
public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs

/-!
# The interior lower Wolff estimate

The annular mass bound and its dyadic sum control the interior Wolff
potential by the value at the centre of the ball. This is the lower
bound in Korte–Kuusi, Theorem 3.1.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- For `2 < p < n` and `ν, Λ > 0` there is `C = C(n, p, ν, Λ) ≥ 1` such that for every open `U`,
structural strictly monotone field `b` on `U`, closed ball `Bc(x, 2R) ⊆ U`, `R > 0`, and
superharmonic `u` on `U` with Riesz measure `μ`, nonnegative on `B(x, 2R)`:
`W^μ(x, R) ≤ C u(x)` in `EReal`. -/
theorem exists_wolff_le_value_of_closed_double {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → {y | len (y - x) ≤ 2 * R} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure U), Positive.IsSuperharmonic U p b u →
        Positive.IsRieszMeasure U b u μ →
        (∀ y ∈ (euclidBall x (2 * R) : Set (Fin n → ℝ)), 0 ≤ u y) →
        (wolff p (by linarith) (μ.map Subtype.val) x R : EReal) ≤ (C : EReal) * u x := by
  exact WI2_exists_wolff_le_of_annular p hp hpn ν Λ hν
    (WI2_annular_estimate p hp hpn ν Λ hν hΛ)

end PLaplace

end
