/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.SteffenPolyhedron.Errata

/-!
# Steffen's flexible polyhedron is embedded

Source: url:https://arxiv.org/abs/2508.02392
Authors: Google DeepMind
Status: verified
Main declarations: `SteffenPolyhedron.steffenPolyhedron_isEmbedded`,
  `SteffenPolyhedron.steffenFlex_isFlexOf`,
  `SteffenPolyhedron.exists_pos_forall_isEmbeddedPolyhedron_steffenFlex`,
  `SteffenPolyhedron.steffenFlex_isEmbedded_at_arcsin_9_40`,
  `SteffenPolyhedron.steffenFlex_not_isEmbedded_at_arcsin_19_80`
Tags: flexible-polyhedra, steffen-polyhedron, polyhedral-surfaces, interval-arithmetic
MSC: 52B10, 52C25, 57Q15
-/

/-!
# The problem

Steffen's polyhedron is a triangulated sphere in `ℝ³` with nine vertices and fourteen triangles
which flexes: it moves continuously while every face stays rigid. Alexandrov and Volokitin prove
that it is embedded, that is, has no self-intersection, both at rest and for a range of positions
of the flex.

# The proof

The coordinates are exact. For each pair of an edge and a triangle, intersection is excluded by
signs of determinants of the vertices, bounded by interval arithmetic in the kernel. The same check
proves the flexed polyhedron embedded at `t = arcsin (9/40)`, about 13.0°, and finds a
self-intersection at `t = arcsin (19/80)`, about 13.7°. `Errata.lean` records three points where the
paper must be corrected and proves the corrected statements.

# Sources

V. Alexandrov and E. Volokitin, *Steffen's flexible polyhedron is embedded. A proof via symbolic
computations*, J. Geom. Graph. 29 (2025), 79–88, arXiv:2508.02392 (CC BY 4.0).

The formalization is Google DeepMind's, copied from google-deepmind/formal-papers-2025
(Apache-2.0), commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7, `arxiv/2508.02392`. The files in
`PaperLib/` come from PaperLib, google-deepmind/formal-papers, release v4.36.0, commit
73c76b4ba5589d4214cc55baeacc7d3984d29c86, trimmed to the declarations this project uses.

The flex construction is the paper's (Section 2). The Lean development adds the explicit
parameter interval `(-1/2, 1/2)` of the flex, a form of Lemma 1 without the connectedness
assumption (`lemma1_not_injective_iff`), and the exact volume along the flex.
-/
