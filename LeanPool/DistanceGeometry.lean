/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import LeanPool.DistanceGeometry.Defs
public import LeanPool.DistanceGeometry.Schoenberg
public import LeanPool.DistanceGeometry.SchoenbergHard
public import LeanPool.DistanceGeometry.TriangleFromCenters
public import LeanPool.DistanceGeometry.Trilateration
public import LeanPool.DistanceGeometry.UnitCirclePoints
public import LeanPool.DistanceGeometry.CayleyMengerVolume
import Mathlib.Tactic.Positivity.Finset

/-!
# Euclidean Distance Geometry

Source: doi:10.2307/1968654
Authors: Egor Lyfar, Michel Hua
Status: verified
Main declarations: `DistanceGeometry.schoenberg`, `DistanceGeometry.trilateration_le_two`,
  `DistanceGeometry.exists_triangle_circumcenter_orthocenter_incenter_iff`,
  `DistanceGeometry.range_points_eq_of_centers_eq`
Tags: distance-geometry, euclidean-geometry, linear-algebra, cayley-menger, triangle-centers, euler
MSC: 51K05, 52C99, 15A18, 51M04
-/

@[expose] public section

/-!
This project develops four parts of finite Euclidean distance geometry: both
directions of Schoenberg's basepoint-centered Gram characterization with a rank-controlled
positive-semidefinite factorization, a codimension-one trilateration bound,
the Cayley--Menger determinant through the segment and triangle cases, including
the triangle-area identity underlying Heron's formula, and Euler's problem of finding a triangle
from its circumcenter, its orthocenter and its incenter.
-/
