/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

module

public import LeanPool.CrossingInequalities.Bounds

/-!
# Four-planar graphs and the crossing lemma

Source: url:https://github.com/caiusdfolkerts/crossing-inequalities/tree/d3d8f366d307f2d8d4752aac8058448d5d7fae1c
Authors: Caius Folkerts, The Formal Papers Authors
Status: verified
Main declarations: `PaperLib.SimpleGraph.IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le`,
  `PaperLib.SimpleGraph.pach_radoicic_tardos_toth_linear_crossing_le`,
  `PaperLib.SimpleGraph.ackerman_linear_topologicalCrossingNumber_le_of_four_le`,
  `PaperLib.SimpleGraph.ackerman_linear_topologicalCrossingNumber_ge`,
  `PaperLib.SimpleGraph.ackerman_sharp_div_le_topologicalCrossingNumber`,
  `PaperLib.SimpleGraph.ackerman_div_le_topologicalCrossingNumber`
Tags: graph-theory, crossing-number, planarization, discharging
MSC: 05C10, 05C35
-/
/-!
## Source and attribution

The pinned upstream repository reproduces the exact statements in
[Challenge.lean](https://github.com/caiusdfolkerts/crossing-inequalities/tree/d3d8f366d307f2d8d4752aac8058448d5d7fae1c/Challenge.lean) and records the dependency sources
in [THIRD_PARTY.md](https://github.com/caiusdfolkerts/crossing-inequalities/tree/d3d8f366d307f2d8d4752aac8058448d5d7fae1c/THIRD_PARTY.md). This port integrates the Lean proof and its
drawing infrastructure.

### Upstream license notices

Four-planar graphs and the crossing lemma
Copyright 2026 Caius Folkerts

This project includes modified work from The Formal Papers Authors,
Formal Papers and PaperLib, https://github.com/google-deepmind/formal-papers.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.

Adaptations of the graphical zonotopes formalization
Copyright 2026 Caius Folkerts. Original code and documentation are licensed under
the Apache License, Version 2.0. Third-party source headers and license terms
remain in force.

Adaptations of Schoenflies/Realization.lean
Copyright (c) 2026 Álvaro Begué. All rights reserved.
https://github.com/alonamaloh/schoenflies-lean

The code above is licensed under the Apache License, Version 2.0.
See LICENSE and THIRD_PARTY.md.

The four-plane argument adapts Aaron Büngener, A Simplified Proof for the
Edge-Density of 4-Planar Graphs, https://arxiv.org/abs/2509.20999v3,
under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
The treatment of isolated triples and the drawing assumptions have changed.
No manuscript is included.
-/
