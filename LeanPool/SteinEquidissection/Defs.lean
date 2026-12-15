/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.AreaForm
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Definitions for Stein's equidissection conjecture

The planar definitions used in the equidissection theorem.

* `triangle`, `triangleArea`, `IsEquidissection`: closed plane triangles, their areas, and
  dissections of a plane set into triangles of equal area.
* `leftNormal`, `IsOrientedBoundary`, `BalancedPolygon`: plane sets bounded by finitely many
  oriented segments, with a balance condition extending Stein's special polygons.
-/

@[expose] public section

namespace SteinEquidissection

/-- The closed triangle in the plane `ℝ²` with vertices `T 0`, `T 1`, `T 2`: their convex hull. -/
def triangle (T : Fin 3 → ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range T)

/-- The area `|det(T 1 - T 0, T 2 - T 0)| / 2` of the triangle with vertices `T 0`, `T 1`,
`T 2`. -/
noncomputable def triangleArea (T : Fin 3 → ℝ × ℝ) : ℝ :=
  |areaForm (T 1 - T 0) (T 2 - T 0)| / 2

/-- The triangles `T 0, …, T (n - 1)` form an equidissection of the set `P ⊆ ℝ²`: they are
nondegenerate (positive area), all have the same area, have pairwise disjoint interiors, and
their union is `P`. -/
def IsEquidissection (P : Set (ℝ × ℝ)) {n : ℕ} (T : Fin n → Fin 3 → ℝ × ℝ) : Prop :=
  (∀ i, 0 < triangleArea (T i)) ∧
  (∀ i j, triangleArea (T i) = triangleArea (T j)) ∧
  (∀ i j, i ≠ j → Disjoint (interior (triangle (T i))) (interior (triangle (T j)))) ∧
  ⋃ i, triangle (T i) = P

/-- The vector `w` rotated by a quarter turn counterclockwise; it points to the left of `w`. -/
def leftNormal (w : ℝ × ℝ) : ℝ × ℝ :=
  (-w.2, w.1)

/-- The oriented segments `a j → b j` form the oriented boundary of the plane set `P`:
the segments are nondegenerate, their union is the topological boundary of `P`, two different
segments meet in at most one point, and at every relative interior point `x` of a segment the set
`P` lies locally to the left and its complement locally to the right: moving from `x` a short
distance along the left normal of the segment stays in `P`, and moving a short distance along the
right normal leaves `P`. -/
def IsOrientedBoundary (P : Set (ℝ × ℝ)) {k : ℕ} (a b : Fin k → ℝ × ℝ) : Prop :=
  (∀ j, a j ≠ b j) ∧
  frontier P = ⋃ j, segment ℝ (a j) (b j) ∧
  (∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Subsingleton) ∧
  ∀ j, ∀ x ∈ openSegment ℝ (a j) (b j), ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
    x + t • leftNormal (b j - a j) ∈ P ∧ x - t • leftNormal (b j - a j) ∉ P

/-- A compact plane set `P` with an oriented polygonal boundary whose oriented edge vectors
parallel to each nonzero direction sum to zero. This extends Stein's definition of a special
polygon, which requires simple connectivity (doi:10.1007/s004540010021, p. 141). The predicate
also allows regions with holes or multiple components. -/
def BalancedPolygon (P : Set (ℝ × ℝ)) : Prop :=
  IsCompact P ∧ ∃ (k : ℕ) (a b : Fin k → ℝ × ℝ), IsOrientedBoundary P a b ∧
    ∀ u : ℝ × ℝ, u ≠ 0 → ∑ j with areaForm (b j - a j) u = 0, (b j - a j) = 0

end SteinEquidissection
