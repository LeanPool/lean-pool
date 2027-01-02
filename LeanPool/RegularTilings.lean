/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import LeanPool.RegularTilings.Symmetries
public import LeanPool.RegularTilings.Trichotomy
public import LeanPool.RegularTilings.Uniqueness

/-!
# Regular tilings and their Coxeter groups

Source: doi:10.1007/978-3-662-21943-0
Authors: Michel Hua
Status: verified
Main declarations: `LeanPool.RegularTilings.exists_tiling`,
  `LeanPool.RegularTilings.exists_cellular_tiling`,
  `LeanPool.RegularTilings.exists_isometry_not_act`,
  `LeanPool.RegularTilings.MirrorSystem.IsTame.isChamberAction`,
  `LeanPool.RegularTilings.MirrorSystem.act_eq_self_iff`,
  `LeanPool.RegularTilings.MirrorSystem.IsTame.stabiliser_cases`,
  `LeanPool.RegularTilings.MirrorSystem.IsTame.free_iff`,
  `LeanPool.RegularTilings.isSpherical_of_normals`,
  `LeanPool.RegularTilings.isEuclidean_of_normals`, `LeanPool.RegularTilings.finite_iff`,
  `LeanPool.RegularTilings.natCard_mul_eq`, `LeanPool.RegularTilings.infinite_and_isSolvable_iff`,
  `LeanPool.RegularTilings.exists_freeGroup_two_iff`, `LeanPool.RegularTilings.isSpherical_iff`,
  `LeanPool.RegularTilings.isEuclidean_iff`, `LeanPool.RegularTilings.evenHom_injective_and_range`,
  `LeanPool.RegularTilings.tiling_unique`,
  `LeanPool.RegularTilings.HalfPlane.isHyperbolic_of_normals`,
  `LeanPool.RegularTilings.HalfPlane.cosh_edge`
Tags: coxeter-groups, tilings, reflection-groups, hyperbolic-geometry
MSC: 20F55, 51F15, 52C20
-/

/-!
## Overview

**Convention.** `{p, q}` is the usual Schläfli symbol: the faces have `p` sides and `q` of them meet
at every vertex. An infinite order is written `0`. The group of `{p, q}` is the Coxeter group with
three generators `s₀, s₁, s₂` in which `s₀ s₁` has order `p`, `s₁ s₂` has order `q` and `s₀ s₂` has
order `2`, for `p, q ≠ 1`. All the results are stated for an arbitrary `CoxeterSystem` of Mathlib
with this matrix (`schlafliMatrix`).

The four parts of the project are the following.

* **The tilings** (`exists_tiling`). The generators act by reflections with the prescribed cosine
  relations for the orders `p`, `2` and `q`. The mirrors lie on the sphere if
  `1 / p + 1 / q > 1 / 2`, in the Euclidean plane if `1 / p + 1 / q = 1 / 2`, or in the
  upper half-plane if `1 / p + 1 / q < 1 / 2`. The action is faithful and proper, and the closed
  chamber is a strict fundamental domain.
* **The cells and the symmetries** (`exists_cellular_tiling`). The translates of a chamber side
  cover the edge set. Open faces are discs and open edges are intervals. A face has `p` edges
  when `p ≠ 0` and infinitely many when `p = 0`. Each vertex is on `q` edges, and the vertex set
  is empty when `q = 0`. The isometries preserving both the edge set and vertex set are those of
  the Coxeter group, except for `p = 2` and `q = 0` (`exists_isometry_not_act`).
* **The groups.** The group is finite in the first case, infinite and solvable in the second, and it
  contains a free group on two generators in the third; these are equivalences (`finite_iff`,
  `infinite_and_isSolvable_iff`, `exists_freeGroup_two_iff`).
* **The uniqueness** (`tiling_unique`). Two tilings of type `{p, q}` by the reflections in great
  circles of the sphere, or in geodesics of the upper half-plane, differ by an isometry, and two
  tilings by the reflections in lines of the plane differ by a similarity. Three geodesics of the
  upper half-plane without a common point make the angles `π / p`, `π / 2`, `π / q` only if
  `1 / p + 1 / q < 1 / 2` (`HalfPlane.isHyperbolic_of_normals`); the edge and the radii of the two
  circles of a face are then computed (`HalfPlane.cosh_edge`, `HalfPlane.cosh_dist_centre_mul_sin`,
  `HalfPlane.cosh_dist_centre_vertex`).

**What is left out.** The symbols `{1, q}` and `{p, 1}`, which do not define a Coxeter matrix. The
triangles without a right angle: the theorem on mirrors is proved for every Coxeter matrix, but the
three geometries are treated for `m₀₂ = 2` only. The spherical and planar converses use the
prescribed Gram matrix of the mirror normals, with a nonconcurrence hypothesis on the great
circles. The uniqueness is that of the tilings whose mirrors are geodesics: that the fixed points
of every system of reflections satisfying the conditions form a geodesic is not proved.

The files:

* `LeanPool.RegularTilings.MirrorSystem`: reflections of a metric space satisfying the relations of
  the geometric representation of a Coxeter matrix; the chamber as a strict fundamental domain.
* `LeanPool.RegularTilings.Schlafli`: the Coxeter matrix of `{p, q}`, the three cases, the lists.
* `LeanPool.RegularTilings.Geometries`: reflections of the sphere, the plane and the upper
  half-plane.
* `LeanPool.RegularTilings.Mirrors`: the three triangles.
* `LeanPool.RegularTilings.Tiling`: the tilings, the stabilisers, the subgroups acting freely.
* `LeanPool.RegularTilings.Stars`: the open star of a face of the chamber.
* `LeanPool.RegularTilings.Cells`: the faces and the edges, and their incidence.
* `LeanPool.RegularTilings.CellsGeometry`: the faces and the edges are cells, in the three cases.
* `LeanPool.RegularTilings.Isometries`: the isometries of the tiling, for `q` finite.
* `LeanPool.RegularTilings.IsometriesIdeal`: the isometries of the tiling, for `q` infinite.
* `LeanPool.RegularTilings.Symmetries`: the group of the isometries of the tiling.
* `LeanPool.RegularTilings.ReflectionRep`: free subgroups and solvability for groups generated by
  three reflections of `ℝ³`.
* `LeanPool.RegularTilings.Trichotomy`: the three cases for the Coxeter group.
* `LeanPool.RegularTilings.Hyperboloid`: three geodesics of the upper half-plane are determined, up
  to an isometry, by their mutual position.
* `LeanPool.RegularTilings.Uniqueness`: the uniqueness of the tilings, and the lengths.

Tau Ceti provides the geometric representation of a Coxeter group and the sign of its roots, the
parabolic subgroups, the ping-pong lemma, and the triangle groups with their orders.

References: H. S. M. Coxeter, W. O. J. Moser, *Generators and relations for discrete groups*,
Springer; N. Bourbaki, *Groupes et algèbres de Lie*, chapitres IV à VI, chapter V, § 4; P. de la
Harpe, *Groupes de Coxeter infinis non affines*, Expositiones Mathematicae 5 (1987), 91–96.
-/
