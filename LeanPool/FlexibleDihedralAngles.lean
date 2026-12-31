/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.FlexibleDihedralAngles.MainTheorem

/-!
# A flexible polyhedron without self-intersections, all of whose dihedral angles change

Source: url:https://arxiv.org/abs/2406.14147
Authors: Google DeepMind
Status: verified
Main declarations: `FlexibleDihedralAngles.thrm1_flexible_polyhedron_all_dihedrals_change`,
  `FlexibleDihedralAngles.probl1_affirmative`, `FlexibleDihedralAngles.thrm1_polyP`,
  `FlexibleDihedralAngles.isSpatialFlex_steffenFlex`,
  `FlexibleDihedralAngles.hasNoSelfIntersections_steffenFlex`
Tags: flexible-polyhedra, steffen-polyhedron, dihedral-angles, polyhedral-surfaces
MSC: 52B10, 52C25, 51M20
-/

/-!
# The problem

A flexible polyhedron moves continuously while every face stays rigid. Sabitov asked whether there
is a closed flexible polyhedron in `ℝ³` without self-intersections all of whose dihedral angles
change during the flex. Alexandrov and Volokitin answer yes for a sphere-homeomorphic polyhedron
of 26 vertices, 72 edges and 48 triangles. Their introduction credits O. A. Zaslavsky's 2019
graduate work for the earlier construction of the same polyhedron.

# The proof

The polyhedron is glued from copies of a modified Steffen polyhedron, whose flex is given by
explicit curves. The flex is shown to keep every edge length and to stay free of
self-intersections for small parameters, and each of the 72 dihedral angles is shown to vary.

# Sources

V. Alexandrov and E. Volokitin, *A flexible polyhedron without self-intersections in Euclidean
3-space, all of whose dihedral angles change during a flex*, Sib. Math. J. 65 (2024),
arXiv:2406.14147 (CC BY 4.0).

The formalization is Google DeepMind's, copied from google-deepmind/formal-papers-2024
(Apache-2.0), commit 386f845dce130a8604f86e8df99303918c544a9f, `arxiv/2406.14147`.
-/
