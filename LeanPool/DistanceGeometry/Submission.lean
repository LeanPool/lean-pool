/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DistanceGeometry.SchoenbergHard
public import LeanPool.DistanceGeometry.TriangleFromCenters
public import LeanPool.DistanceGeometry.Trilateration
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_schoenberg :
    ∀ {n k : ℕ} [NeZero n] {D : Matrix (Fin n) (Fin n) ℝ},
      DistanceGeometry.IsPreDistMatrix D →
        (DistanceGeometry.EmbedsIn D k ↔
          (DistanceGeometry.centeredGram D).PosSemidef ∧
            (DistanceGeometry.centeredGram D).rank ≤ k) :=
  _root_.DistanceGeometry.schoenberg

public theorem problem_trilateration_le_two :
    ∀ {c : Fin 3 → EuclideanSpace ℝ (Fin 3)},
      AffineIndependent ℝ c →
        ∀ (r : Fin 3 → ℝ), (DistanceGeometry.trilaterationSet c r).encard ≤ 2 :=
  _root_.DistanceGeometry.trilateration_le_two

public theorem problem_exists_triangle_circumcenter_orthocenter_incenter_iff.{u, v} :
    ∀ {V : Type u} {P : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
      [NormedAddTorsor V P],
      Module.finrank ℝ V = 2 →
        ∀ {O H I : P}, H ≠ O →
          ((∃ T : Affine.Triangle ℝ P,
              T.circumcenter = O ∧ T.orthocenter = H ∧ T.incenter = I) ↔
            2 * dist H I ^ 2 + dist I O ^ 2 < dist H O ^ 2 ∧
              dist H O ^ 2 < 2 * dist H I ^ 2 + 2 * dist I O ^ 2) :=
  _root_.DistanceGeometry.exists_triangle_circumcenter_orthocenter_incenter_iff

public theorem problem_range_points_eq_of_centers_eq.{u, v} :
    ∀ {V : Type u} {P : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
      [NormedAddTorsor V P],
      Module.finrank ℝ V = 2 →
        ∀ {T T' : Affine.Triangle ℝ P}, T.orthocenter ≠ T.circumcenter →
          T'.circumcenter = T.circumcenter → T'.orthocenter = T.orthocenter →
            T'.incenter = T.incenter → Set.range T'.points = Set.range T.points :=
  _root_.DistanceGeometry.range_points_eq_of_centers_eq
