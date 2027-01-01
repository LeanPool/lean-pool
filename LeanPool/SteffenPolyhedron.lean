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
embeddedness at rest and infer embeddedness for sufficiently small flex parameters. The Lean
development certifies those claims and the two flex configurations that Section 5 tests
numerically.

# The proof

The coordinates are exact. The certificate checks edge–triangle pairs using determinant signs
bounded by interval arithmetic. It proves embeddedness at rest and at `t = arcsin (9/40)`,
about 13.0°, and finds intersections at `t = arcsin (19/80)`, about 13.7°. Continuity establishes
embeddedness on some open neighborhood of zero. `Errata.lean` gives source corrections, including
the displacement calculation for the smaller sample angle.

# Sources

V. Alexandrov and E. Volokitin, *Steffen's flexible polyhedron is embedded. A proof via symbolic
computations*, J. Geom. Graph. 29 (2025), 79–88, arXiv:2508.02392 (CC BY 4.0).

The formalization is Google DeepMind's, copied from google-deepmind/formal-papers-2025
(Apache-2.0), commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7, `arxiv/2508.02392`. The files in
`PaperLib/` come from PaperLib, google-deepmind/formal-papers, release v4.36.0, commit
73c76b4ba5589d4214cc55baeacc7d3984d29c86, trimmed to the declarations this project uses.

The flex construction is the paper's (Section 2). The Lean development adds the explicit
parameter interval `(-1/2, 1/2)` of the flex, versions of Lemma 1 for possibly disconnected
complexes of dimension at most two, and an exact volume calculation along this flex.
-/
