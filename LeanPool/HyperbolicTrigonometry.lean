/-
Copyright (c) 2027 Wan Yang, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wan Yang, Michel Hua
-/

module

public import LeanPool.HyperbolicTrigonometry.Congruence

/-!
# Hyperbolic trigonometry and the congruence of hyperbolic triangles

Source: url:https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Trigonometry/TriangleCosineRule.lean
Authors: Wan Yang, Michel Hua
Status: verified
Main declarations: `LeanPool.HyperbolicTrigonometry.cosh_dist_eq`,
  `LeanPool.HyperbolicTrigonometry.sinh_mul_sin_eq`,
  `LeanPool.HyperbolicTrigonometry.cos_add_cos_mul_cos`,
  `LeanPool.HyperbolicTrigonometry.congruent_of_interiorAngle_eq`,
  `LeanPool.HyperbolicTrigonometry.exists_dist_eq_iff`
Tags: hyperbolic-geometry, hyperbolic-trigonometry, upper-half-plane, triangles
MSC: 51M10, 51M09
-/

/-!
## Overview

* `LeanPool.HyperbolicTrigonometry.Rules`: the two cosine rules, the sine rule, and the hyperbolic
  theorem of Pythagoras.
* `LeanPool.HyperbolicTrigonometry.Congruence`: two triangles are congruent if they have the same
  sides, or two sides and the angle between them in common, or the same angles; congruent triangles
  have the same angles; there is a triangle with two given sides and a given angle between them,
  and one with three given sides if and only if they satisfy the triangle inequalities.

A triangle is given by three points of `ℍ`, with the metric of Mathlib, and its angles are the
`UpperHalfPlane.interiorAngle` of Tau Ceti, the angles between the geodesics which join them.
Congruence is the relation `≅` of Mathlib. Tau Ceti also proves that three numbers are the angles of
a triangle if and only if their sum is less than `π`; this is not repeated here.

The tangent vector of a side, and the route from the first cosine rule to the other results, are
adapted from the library *Low-dimensional topology and geometry in Lean* of Wan Yang, with the
agreement of its author.

## References

* A. F. Beardon, *The Geometry of Discrete Groups*, Springer, 1983, chapter 7.
-/
