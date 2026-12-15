/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

module

public import LeanPool.OpaqueSets
meta import LeanPoolLinters.Challenge

/-! # A sharp shape-dependent Jones bound for opaque barriers -/

challenge_pair

open MeasureTheory Metric OpaqueSets Set
open scoped ENNReal

/-- The barrier infimum exceeds half the boundary measure by the explicit John-axis correction. -/
public theorem sharpJonesLower : ∀ (m : ℕ) (K : Set (Space (m + 2))) (a : Fin (m + 2) → ℝ),
    FullBody K → JohnAxes K a →
      hmeasure (m + 1) (frontier K) / 2 +
        ENNReal.ofReal (coefficient m (1 / 10 ^ 700) * shape a) ≤ barrierInf K :=
  OpaqueSets.Palomar.sharp_jones_lower

/-- Affine cones attain the same order of excess for every prescribed positive ordered axis list. -/
public theorem matchingCone : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a : Fin (m + 2) → ℝ,
    Antitone a → (∀ i, 0 < a i) →
      ∃ (T : (Space (m + 1) × ℝ) ≃ₗ[ℝ] Space (m + 2)) (p : Space (m + 2)),
        let K := (fun z ↦ p + T z) '' unitSolidCone (Space (m + 1))
        FullBody K ∧ JohnAxes K a ∧
          barrierInf K ≤ hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal (C * shape a) :=
  OpaqueSets.Palomar.matching_cone

/-- Every full-dimensional compact convex body has a positive gap uniform over its opaque barriers.
-/
public theorem fixedBodyGap : ∀ {m : ℕ} {K : Set (Space (m + 2))}, FullBody K →
    ∃ gap : ℝ, 0 < gap ∧
      hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal gap ≤ barrierInf K :=
  OpaqueSets.Palomar.fixed_body_gap

/-- In dimension two, minimum width and diameter bound the excess of a finite-cost barrier. -/
public theorem planarWidthBound : ∀ L T : Set (Space 2), FullBody L → Rectifiable 1 T →
    hmeasure 1 T ≠ ⊤ → BlocksLines L T →
      (1 / 10 ^ 700) * (planeWidth L) ^ 2 / (8 * diam L) ≤
        (hmeasure 1).real T - (hmeasure 1).real (frontier L) / 2 :=
  OpaqueSets.Palomar.planar_width_bound

/-- For compact targets, finite rectangular barriers recover the unrestricted infimum. -/
public theorem finiteRectangleInfimum : ∀ {m : ℕ} {K : Set (Space (m + 2))}, IsCompact K →
  rectangleInf K = barrierInf K :=
  OpaqueSets.Palomar.finite_rectangle_infimum

/-- An opaque barrier of the unit equilateral triangle has cost at least 1.500166. -/
public theorem unitEquilateralBound : ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6) ≤ barrierInf
  (convexHull ℝ
    ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]} : Set (Space 2))) :=
  OpaqueSets.Palomar.unit_equilateral_bound
